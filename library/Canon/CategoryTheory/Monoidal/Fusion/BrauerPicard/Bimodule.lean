import Canon.CategoryTheory.Monoidal.Fusion.ModuleCategory.TensorProduct
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

universe w v₁ u₁ v₂ u₂ v₃ u₃ v₄ u₄ v₅ u₅

namespace CategoryTheory

open MonoidalCategory MonoidalLeftAction MonoidalRightAction BimoduleAction
  Functor.LaxLeftLinear Functor.LaxRightLinear Functor.OplaxRightLinear Functor.OplaxMonoidal
  Functor.OplaxLeftLinear

attribute [local instance] CategoryTheory.GrFGModuleCat.instMonoidalCategory
  CategoryTheory.GrFGModuleCat.instRigidCategory

namespace MonoidalCategory

section Bimod

variable (C : Type u₁) [Category.{v₁} C] [MonoidalCategory C] (D : Type u₂) [Category.{v₂} D]
  [MonoidalCategory D] (M : Type u₃) [Category.{v₃} M] [MonoidalLeftAction C M]
  [MonoidalRightAction D M] [BimoduleAction C D M] (N : Type u₄) [Category.{v₄} N]
  [MonoidalLeftAction C N] [MonoidalRightAction D N] [BimoduleAction C D N]

/-- A `(C, D)`-bimodule functor `M → N` (a 1-morphism of `Bimodc`): a functor with a left
`C`-linear and a right `D`-linear structure (Mathlib's `LeftLinear`, `RightLinear`) whose lineators
are compatible with the middle associators of `M` and `N`.
See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, §3.2, unnumbered (prose).
Catalogue: rt-con-2-category-bimodule-categories-fusion-category. -/
structure BimoduleFunctor where
  /-- The underlying functor. -/
  functor : M ⥤ N
  [leftLinear : functor.LeftLinear C]
  [rightLinear : functor.RightLinear D]
  μ_middleAssoc (c : C) (m : M) (d : D) :
    μₗ functor c m ⊵ᵣ d ≫ μᵣ functor (c ⊙ₗ m) d ≫ functor.map (middleAssoc c m d).hom =
      (middleAssoc (B := D) c (functor.obj m) d).hom ≫ c ⊴ₗ μᵣ functor m d ≫
        μₗ functor c (m ⊙ᵣ d)

attribute [instance] BimoduleFunctor.leftLinear BimoduleFunctor.rightLinear

variable {C D M N}

/-- A morphism of bimodule functors (a 2-morphism of `Bimodc`): a natural transformation commuting
with the left and the right lineators.
See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, §3.2, unnumbered (prose).
Catalogue: rt-con-2-category-bimodule-categories-fusion-category. -/
@[ext]
structure BimoduleFunctor.Hom (F G : BimoduleFunctor C D M N) where
  /-- The underlying natural transformation. -/
  natTrans : F.functor ⟶ G.functor
  comm_left (c : C) (m : M) :
    μₗ F.functor c m ≫ natTrans.app (c ⊙ₗ m) = c ⊴ₗ natTrans.app m ≫ μₗ G.functor c m
  comm_right (m : M) (d : D) :
    μᵣ F.functor m d ≫ natTrans.app (m ⊙ᵣ d) = natTrans.app m ⊵ᵣ d ≫ μᵣ G.functor m d

/-- The hom-category `Bimodc(M, N)`: bimodule functors and their morphisms, vertical composition.
See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, §3.2, unnumbered (prose).
Catalogue: rt-con-2-category-bimodule-categories-fusion-category. -/
instance BimoduleFunctor.category : Category (BimoduleFunctor C D M N) where
  Hom := BimoduleFunctor.Hom
  id F := ⟨𝟙 _,
    fun c m => by simp only [NatTrans.id_app, Category.comp_id,
      MonoidalLeftAction.actionHomRight_id, Category.id_comp],
    fun m d => by simp only [NatTrans.id_app, Category.comp_id,
      MonoidalRightAction.id_actionHomLeft, Category.id_comp]⟩
  comp η θ := ⟨η.natTrans ≫ θ.natTrans,
    fun c m => by simp only [NatTrans.comp_app, reassoc_of% η.comm_left c m, θ.comm_left c m,
      MonoidalLeftAction.actionHomRight_comp, Category.assoc],
    fun m d => by simp only [NatTrans.comp_app, reassoc_of% η.comm_right m d, θ.comm_right m d,
      MonoidalRightAction.comp_actionHomLeft, Category.assoc]⟩
  id_comp _ := BimoduleFunctor.Hom.ext (Category.id_comp _)
  comp_id _ := BimoduleFunctor.Hom.ext (Category.comp_id _)
  assoc _ _ _ := BimoduleFunctor.Hom.ext (Category.assoc _ _ _)

variable (C D M) in
/-- The identity 1-morphism of `Bimodc`: the identity functor with identity lineators.
See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, §3.2, unnumbered (prose).
Catalogue: rt-con-2-category-bimodule-categories-fusion-category. -/
def BimoduleFunctor.id : BimoduleFunctor C D M M where
  functor := 𝟭 M
  μ_middleAssoc c m d := by
    change 𝟙 (c ⊙ₗ m) ⊵ᵣ d ≫ 𝟙 _ ≫ (middleAssoc c m d).hom =
      (middleAssoc c m d).hom ≫ c ⊴ₗ 𝟙 (m ⊙ᵣ d) ≫ 𝟙 _
    simp only [MonoidalRightAction.id_actionHomLeft, MonoidalLeftAction.actionHomRight_id,
      Category.id_comp, Category.comp_id]

variable {P : Type u₅} [Category.{v₅} P] [MonoidalLeftAction C P] [MonoidalRightAction D P]
  [BimoduleAction C D P]

/-- Composition of 1-morphisms of `Bimodc`: `F ⋙ G` with the composed lineators
`μ = μ_G ≫ G(μ_F)`; no relative Deligne product is involved.
See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, §3.2, unnumbered (prose).
Catalogue: rt-con-2-category-bimodule-categories-fusion-category. -/
def BimoduleFunctor.comp (F : BimoduleFunctor C D M N) (G : BimoduleFunctor C D N P) :
    BimoduleFunctor C D M P where
  functor := F.functor ⋙ G.functor
  μ_middleAssoc c m d := by
    have hF := congrArg G.functor.map (F.μ_middleAssoc c m d)
    simp only [Functor.map_comp] at hF
    change (μₗ G.functor c (F.functor.obj m) ≫ G.functor.map (μₗ F.functor c m)) ⊵ᵣ d ≫
        (μᵣ G.functor (F.functor.obj (c ⊙ₗ m)) d ≫ G.functor.map (μᵣ F.functor (c ⊙ₗ m) d)) ≫
          G.functor.map (F.functor.map (middleAssoc c m d).hom) =
      (middleAssoc c (G.functor.obj (F.functor.obj m)) d).hom ≫
        c ⊴ₗ (μᵣ G.functor (F.functor.obj m) d ≫ G.functor.map (μᵣ F.functor m d)) ≫
          μₗ G.functor c (F.functor.obj (m ⊙ᵣ d)) ≫ G.functor.map (μₗ F.functor c (m ⊙ᵣ d))
    simp only [MonoidalRightAction.comp_actionHomLeft, MonoidalLeftAction.actionHomRight_comp,
      Category.assoc]
    rw [μᵣ_naturality_left_assoc G.functor, hF,
      reassoc_of% (G.μ_middleAssoc c (F.functor.obj m) d), ← μₗ_naturality_right_assoc]

/-- Left whiskering of a 2-morphism of `Bimodc` by a 1-morphism: `F ◁ η = η_{F(-)}`.
See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, §3.2, unnumbered (prose).
Catalogue: rt-con-2-category-bimodule-categories-fusion-category. -/
def BimoduleFunctor.whiskerLeft (F : BimoduleFunctor C D M N) {G H : BimoduleFunctor C D N P}
    (η : BimoduleFunctor.Hom G H) : BimoduleFunctor.Hom (F.comp G) (F.comp H) where
  natTrans := Functor.whiskerLeft F.functor η.natTrans
  comm_left c m := by
    change (μₗ G.functor c (F.functor.obj m) ≫ G.functor.map (μₗ F.functor c m)) ≫
        η.natTrans.app (F.functor.obj (c ⊙ₗ m)) = c ⊴ₗ η.natTrans.app (F.functor.obj m) ≫
          μₗ H.functor c (F.functor.obj m) ≫ H.functor.map (μₗ F.functor c m)
    rw [Category.assoc, η.natTrans.naturality, reassoc_of% (η.comm_left c (F.functor.obj m))]
  comm_right m d := by
    change (μᵣ G.functor (F.functor.obj m) d ≫ G.functor.map (μᵣ F.functor m d)) ≫
        η.natTrans.app (F.functor.obj (m ⊙ᵣ d)) = η.natTrans.app (F.functor.obj m) ⊵ᵣ d ≫
          μᵣ H.functor (F.functor.obj m) d ≫ H.functor.map (μᵣ F.functor m d)
    rw [Category.assoc, η.natTrans.naturality, reassoc_of% (η.comm_right (F.functor.obj m) d)]

/-- Right whiskering of a 2-morphism of `Bimodc` by a 1-morphism: `η ▷ H = H(η)`.
See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, §3.2, unnumbered (prose).
Catalogue: rt-con-2-category-bimodule-categories-fusion-category. -/
def BimoduleFunctor.whiskerRight {F G : BimoduleFunctor C D M N} (η : BimoduleFunctor.Hom F G)
    (H : BimoduleFunctor C D N P) : BimoduleFunctor.Hom (F.comp H) (G.comp H) where
  natTrans := Functor.whiskerRight η.natTrans H.functor
  comm_left c m := by
    change (μₗ H.functor c (F.functor.obj m) ≫ H.functor.map (μₗ F.functor c m)) ≫
        H.functor.map (η.natTrans.app (c ⊙ₗ m)) = c ⊴ₗ H.functor.map (η.natTrans.app m) ≫
          μₗ H.functor c (G.functor.obj m) ≫ H.functor.map (μₗ G.functor c m)
    rw [Category.assoc, ← H.functor.map_comp, η.comm_left, H.functor.map_comp,
      ← μₗ_naturality_right_assoc]
  comm_right m d := by
    change (μᵣ H.functor (F.functor.obj m) d ≫ H.functor.map (μᵣ F.functor m d)) ≫
        H.functor.map (η.natTrans.app (m ⊙ᵣ d)) = H.functor.map (η.natTrans.app m) ⊵ᵣ d ≫
          μᵣ H.functor (G.functor.obj m) d ≫ H.functor.map (μᵣ G.functor m d)
    rw [Category.assoc, ← H.functor.map_comp, η.comm_right, H.functor.map_comp,
      ← μᵣ_naturality_left_assoc]

end Bimod

section Center

variable (C : Type u₁) [Category.{v₁} C] [MonoidalCategory C] (M : Type u₃) [Category.{v₃} M]
  [MonoidalLeftAction C M] [MonoidalRightAction C M] [BimoduleAction C C M]

/-- A central structure on `m` in a `C`-bimodule category: isomorphisms `γ_X : X ⊗ m ≅ m ⊗ X`,
natural in `X`, with `γ_{X⊗Y}` the composite of `γ_Y`, `γ_X` and the associativity constraints.
See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, Definition 2.13.
Catalogue: rt-def-center-bimodule-category. -/
structure BimoduleHalfBraiding (m : M) where
  /-- The isomorphism `γ_X : X ⊙ₗ m ≅ m ⊙ᵣ X`. -/
  γ (X : C) : X ⊙ₗ m ≅ m ⊙ᵣ X
  naturality {X Y : C} (f : X ⟶ Y) : f ⊵ₗ m ≫ (γ Y).hom = (γ X).hom ≫ m ⊴ᵣ f
  hexagon (X Y : C) : (γ (X ⊗ Y)).hom = (αₗ X Y m).hom ≫ X ⊴ₗ (γ Y).hom ≫
    (middleAssoc X m Y).inv ≫ (γ X).hom ⊵ᵣ Y ≫ (αᵣ m X Y).inv

/-- The centre `Z_C(M)`: objects are pairs `(m, γ)` (equivalently bimodule functors `C → M`).
See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, Definition 2.13.
Catalogue: rt-def-center-bimodule-category. -/
def BimoduleCenter := Σ m : M, BimoduleHalfBraiding C M m

variable {C M}

/-- A morphism of `Z_C(M)`: a morphism of `M` commuting with the central structures.
See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, Definition 2.13.
Catalogue: rt-def-center-bimodule-category. -/
@[ext]
structure BimoduleCenter.Hom (X Y : BimoduleCenter C M) where
  /-- The underlying morphism. -/
  hom : X.1 ⟶ Y.1
  comm (U : C) : (X.2.γ U).hom ≫ hom ⊵ᵣ U = U ⊴ₗ hom ≫ (Y.2.γ U).hom

/-- The category structure of `Z_C(M)`.
See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, Definition 2.13.
Catalogue: rt-def-center-bimodule-category. -/
instance BimoduleCenter.category : Category (BimoduleCenter C M) where
  Hom := BimoduleCenter.Hom
  id X := ⟨𝟙 X.1, fun U => by simp only [MonoidalRightAction.id_actionHomLeft, Category.comp_id,
    MonoidalLeftAction.actionHomRight_id, Category.id_comp]⟩
  comp φ ψ := ⟨φ.hom ≫ ψ.hom, fun U => by simp only [MonoidalRightAction.comp_actionHomLeft,
    reassoc_of% φ.comm U, ψ.comm U, MonoidalLeftAction.actionHomRight_comp, Category.assoc]⟩
  id_comp _ := BimoduleCenter.Hom.ext (Category.id_comp _)
  comp_id _ := BimoduleCenter.Hom.ext (Category.comp_id _)
  assoc _ _ _ := BimoduleCenter.Hom.ext (Category.assoc _ _ _)

end Center

section Integral

variable (k : Type w) [Field k] (C : Type u₁) [Category.{v₁} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C]

/-- Auxiliary: a left `C`-module category is integral as a left module category (its internal
Homs exist and `FPdim(Hom(m, m))` is a square integer for every simple `m`), for any left action;
the one-sided conjunct of `IsIntegralInvertibleBimodule`, which asks for a `C`-bimodule category
that is invertible.
See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, Definition 4.11 (the
⸤Equivalently⸥ form), as used in Definition 4.12 (auxiliary; the printed notion of 4.12 is
IsIntegralInvertibleBimodule).
Catalogue: rt-def-integral-invertible-bimodule-category. -/
def IsIntegralBimodule (M : Type u₃) [Category.{v₃} M] [Preadditive M] [Linear k M]
    [MonoidalLeftAction C M] : Prop :=
  ∃ _ : ∀ m : M, (MonoidalLeftAction.actionRight C m).IsLeftAdjoint,
    MonoidalLeftAction.IsIntegralModuleCategory k C M

variable [MonoidalPreadditive C] [MonoidalLinear k C]

/-- `M` is an integral invertible `C`-bimodule category: an invertible `C`-bimodule category
that is integral as a module category, here the left one (`IsIntegralBimodule`: its internal
Homs exist and `FPdim(Hom(m, m))` is a square integer for every simple `m`). Invertibility is the
library's `IsInvertibleBimodule` (a semisimple `N` with `M ⊠_C N ≃ C` and `N ⊠_C M ≃ C`), asked
as a conjunct.
Not claimed: that integrality as a right module category gives the same notion (the source's
remark that the choice of side does not matter); semisimplicity of `M` is not asked.
See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, Definition 4.12.
Catalogue: rt-def-integral-invertible-bimodule-category. -/
def IsIntegralInvertibleBimodule (M : Type u₃) [Category.{v₃} M] [Preadditive M] [Linear k M]
    [MonoidalLeftAction C M] [MonoidalRightAction C M] [BimoduleAction C C M] : Prop :=
  IsInvertibleBimodule k C C M ∧ IsIntegralBimodule k C M

/-- `BrPic₊(C)`: the invertible `C`-bimodule categories that are integral.
See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, p. 25, unnumbered (end of
§4.2).
Catalogue: rt-def-integral-brauer-picard-subgroup-brpic. -/
def integralBrauerPicard : Set (PicardObj.{w, v₁, u₁, v₃, u₃} k C) :=
  {M | IsIntegralBimodule k C M.carrier}

variable (D : Type u₂) [Category.{v₂} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [MonoidalPreadditive D] [MonoidalLinear k D]

set_option linter.checkUnivs false in
/-- A bundled finite semisimple `(C, D)`-bimodule category (an object of `Bimodc`): semisimple,
with finite-dimensional Hom spaces over `k` (`Linear.HomFinite`) and finitely many isomorphism
classes of simple objects (`IsFiniteSemisimpleCategory`), the two fields `FinSemisimpleLinCat`
carries. The classes are meant as the morphisms of `Bimod_ab` (§10, p. 56). Semisimplicity is the
paper's convention (§2.1, pp. 6–7).
Finiteness is the library's reading, narrower than the printed words; p. 56 does not print it.
See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, §3.2, unnumbered (prose).
See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, §10, unnumbered (p. 56).
Catalogue: rt-con-2-category-bimodule-categories-fusion-category. -/
structure BimoduleCat where
  /-- The underlying category. -/
  carrier : Type u₃
  [str : Category.{v₃} carrier]
  [preadditive : Preadditive carrier]
  [linear : Linear k carrier]
  [left : MonoidalLeftAction C carrier]
  [right : MonoidalRightAction D carrier]
  [bimodule : BimoduleAction C D carrier]
  [isSemisimple : IsSemisimpleBimoduleCategory k C D carrier]
  [homFinite : Linear.HomFinite k carrier]
  [finiteSemisimple : IsFiniteSemisimpleCategory carrier]

attribute [instance] BimoduleCat.str BimoduleCat.preadditive BimoduleCat.linear BimoduleCat.left
  BimoduleCat.right BimoduleCat.bimodule BimoduleCat.isSemisimple BimoduleCat.homFinite
  BimoduleCat.finiteSemisimple

variable {k C D} in
/-- Bimodule categories are equivalent if some additive `k`-linear bimodule functor between them
is an equivalence (as `PicardObj.BimoduleEquivalent`).
See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, §10, unnumbered (p. 56).
Catalogue: rt-con-category-bimod-ab-pointed-fusion-categories-bimodule-categor. -/
def BimoduleCat.Equivalent (M N : BimoduleCat.{w, v₁, u₁, v₂, u₂, v₃, u₃} k C D) : Prop :=
  ∃ F : BimoduleFunctor C D M.carrier N.carrier,
    F.functor.Additive ∧ F.functor.Linear k ∧ F.functor.IsEquivalence

set_option linter.checkUnivs false in
/-- Equivalence classes of finite semisimple `(C, D)`-bimodule categories (the hom-sets of
`Bimod_ab`): the representatives are `BimoduleCat`s, Hom-finite over `k` with finitely many
simple classes. The quotient is by the relation generated by `BimoduleCat.Equivalent`;
that this relation is symmetric and transitive (the quasi-inverse of a bimodule equivalence is a
bimodule functor), so that the generated relation is `Equivalent` itself, is not claimed here.
The source's regime, which users of `BimodAb.Hom` and `BimodAb.IsComposite` must carry as
hypotheses: `k` algebraically closed of characteristic 0, `C` and `D` fusion categories; here `k`
is any field and `C`, `D` are any `k`-linear monoidal categories.
Finiteness is the library's reading, narrower than the printed words; p. 56 does not print it.
See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, §10, unnumbered (p. 56).
Catalogue: rt-con-category-bimod-ab-pointed-fusion-categories-bimodule-categor. -/
def BimoduleCat.EquivClass :=
  Quot fun M N : BimoduleCat.{w, v₁, u₁, v₂, u₂, v₃, u₃} k C D => M.Equivalent N

end Integral

set_option linter.checkUnivs false in
/-- `Bimod_ab(A, B)`: classes of `(Vec_B, Vec_A)`-bimodule categories, `A`, `B` finite abelian.
Finiteness is the library's reading, narrower than the printed words; p. 56 does not print it.
See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, §10, unnumbered (p. 56).
Catalogue: rt-con-category-bimod-ab-pointed-fusion-categories-bimodule-categor. -/
abbrev BimodAb.Hom (k : Type w) [Field k] (A B : Type) [AddCommGroup A] [Finite A]
    [AddCommGroup B] [Finite B] :=
  BimoduleCat.EquivClass.{w, w, w + 1, w, w + 1, v₃, u₃} k
    (GrFGModuleCat k (Multiplicative B)) (GrFGModuleCat k (Multiplicative A))

/-- Composition in `Bimod_ab`: `z = y ∘ x` if representatives `N ⊠_{Vec_B} M ≃ P` (a balanced
functor exhibiting `P` as the relative Deligne product, as bimodule categories).
See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, §10, unnumbered (p. 56).
Catalogue: rt-con-category-bimod-ab-pointed-fusion-categories-bimodule-categor. -/
def BimodAb.IsComposite {k : Type w} [Field k] {A B A' : Type} [AddCommGroup A] [Finite A]
    [AddCommGroup B] [Finite B] [AddCommGroup A'] [Finite A'] (x : BimodAb.Hom.{w, v₃, u₃} k A B)
    (y : BimodAb.Hom.{w, v₃, u₃} k B A') (z : BimodAb.Hom.{w, v₃, u₃} k A A') : Prop :=
  ∃ (M : BimoduleCat k (GrFGModuleCat k (Multiplicative B)) (GrFGModuleCat k (Multiplicative A)))
    (N : BimoduleCat k (GrFGModuleCat k (Multiplicative A')) (GrFGModuleCat k (Multiplicative B)))
    (P : BimoduleCat k (GrFGModuleCat k (Multiplicative A')) (GrFGModuleCat k (Multiplicative A)))
    (ι : BalancedFunctor k (GrFGModuleCat k (Multiplicative B)) N.carrier M.carrier P.carrier),
    Quot.mk _ M = x ∧ Quot.mk _ N = y ∧ Quot.mk _ P = z ∧
      Nonempty (ι.BimoduleRelativeTensor (GrFGModuleCat k (Multiplicative A'))
        (GrFGModuleCat k (Multiplicative A)) P.carrier)

section Restrict

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {D : Type u₂} [Category.{v₂} D]
  [MonoidalCategory D] {E : Type u₃} [Category.{v₃} E] [MonoidalCategory E]

attribute [local instance] endofunctorMonoidalCategory in
/-- The left `D`-action on `C` restricted along a tensor functor `F`: `d ⊙ₗ m = F(d) ⊗ m`.
This is only the left action of ENO's `M_α` (there `D = C = Vec_H`, `F = α_*`), generalised to any
tensor functor `F`; `M_α` is assembled with `MonoidalRightAction.restrict`,
`BimoduleAction.restrict` and `TwistedRegular`. The functor `α_*` itself is not constructed here.
See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, §9.1, unnumbered (p. 52).
Catalogue: rt-con-twisted-regular-bimodule-category-m-alpha-vec-h-automorphism. -/
@[instance_reducible]
def MonoidalLeftAction.restrict (F : D ⥤ C) [F.Monoidal] : MonoidalLeftAction D C :=
  actionOfMonoidalFunctorToEndofunctorMop (F ⋙ curriedActionMop C C)

attribute [local instance] endofunctorMonoidalCategory in
/-- The right `E`-action on `C` restricted along a tensor functor `G`: `m ⊙ᵣ e = m ⊗ G(e)`.
This is only the right action of ENO's `M_α`, whose printed case is `E = C`, `G = 𝟭 C`
(`k_x ⊗ k_h = k_{xh}`); a general `G` serves the bimodules `Restricted F G` of §6.
See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, §9.1, unnumbered (p. 52).
Catalogue: rt-con-twisted-regular-bimodule-category-m-alpha-vec-h-automorphism. -/
@[instance_reducible]
def MonoidalRightAction.restrict (G : E ⥤ C) [G.Monoidal] : MonoidalRightAction E C :=
  actionOfMonoidalFunctorToEndofunctor (G ⋙ MonoidalRightAction.curriedAction C C)

attribute [local instance] endofunctorMonoidalCategory in
/-- `C` as a `(D, E)`-bimodule category through tensor functors `F`, `G`: middle associator
`(F d ⊗ m) ⊗ G e ≅ F d ⊗ (m ⊗ G e)` the associator of `C`.
See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, §9.1, unnumbered (p. 52).
Catalogue: rt-con-twisted-regular-bimodule-category-m-alpha-vec-h-automorphism. -/
@[instance_reducible]
def BimoduleAction.restrict (F : D ⥤ C) [F.Monoidal] (G : E ⥤ C) [G.Monoidal] :
    letI := MonoidalLeftAction.restrict F; letI := MonoidalRightAction.restrict G
    BimoduleAction D E C :=
  letI := MonoidalLeftAction.restrict F; letI := MonoidalRightAction.restrict G
  { middleAssoc d m e := α_ (F.obj d) m (G.obj e)
    middleAssoc_naturality_left f m e := associator_naturality_left (F.map f) m (G.obj e)
    middleAssoc_naturality_mid d _ _ g e := associator_naturality_middle (F.obj d) g (G.obj e)
    middleAssoc_naturality_right d m _ _ h := associator_naturality_right (F.obj d) m (G.map h)
    pentagon_left a a' m b := by
      change (α_ (F.obj (a ⊗ a')) m (G.obj b)).hom ≫ (δ F a a' ▷ (m ⊗ G.obj b) ≫
        (α_ (F.obj a) (F.obj a') (m ⊗ G.obj b)).hom) = (δ F a a' ▷ m ≫
        (α_ (F.obj a) (F.obj a') m).hom) ▷ G.obj b ≫ (α_ (F.obj a) (F.obj a' ⊗ m) (G.obj b)).hom ≫
        F.obj a ◁ (α_ (F.obj a') m (G.obj b)).hom
      monoidal
    pentagon_right a m b b' := by
      change (α_ (F.obj a) m (G.obj (b ⊗ b'))).hom ≫ F.obj a ◁ (m ◁ δ G b b' ≫
        (α_ m (G.obj b) (G.obj b')).inv) = ((F.obj a ⊗ m) ◁ δ G b b' ≫
        (α_ (F.obj a ⊗ m) (G.obj b) (G.obj b')).inv) ≫ (α_ (F.obj a) m (G.obj b)).hom ▷ G.obj b' ≫
        (α_ (F.obj a) (m ⊗ G.obj b) (G.obj b')).hom
      monoidal
    triangle_left m b := by
      change (α_ (F.obj (𝟙_ D)) m (G.obj b)).hom ≫ (η F ▷ (m ⊗ G.obj b) ≫
        (λ_ (m ⊗ G.obj b)).hom) = (η F ▷ m ≫ (λ_ m).hom) ▷ G.obj b
      monoidal
    triangle_right a m := by
      change (α_ (F.obj a) m (G.obj (𝟙_ E))).hom ≫ F.obj a ◁ (m ◁ η G ≫ (ρ_ m).hom) =
        (F.obj a ⊗ m) ◁ η G ≫ (ρ_ (F.obj a ⊗ m)).hom
      monoidal }

/-- `C` regarded as a `(D, E)`-bimodule category through `F`, `G` (a type synonym carrying the
actions `MonoidalLeftAction.restrict F`, `MonoidalRightAction.restrict G` as instances).
See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, §6, unnumbered (p. 34).
Catalogue: rt-con-classifying-homomorphism-c-g-brpic-g-extension. -/
@[nolint unusedArguments]
def Restricted (_F : D ⥤ C) (_G : E ⥤ C) : Type u₁ := C

/-- The category structure of `Restricted F G`: that of `C`.
See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, §6, unnumbered (p. 34).
Catalogue: rt-con-classifying-homomorphism-c-g-brpic-g-extension. -/
instance (F : D ⥤ C) (G : E ⥤ C) : Category.{v₁} (Restricted F G) := inferInstanceAs (Category C)

/-- The preadditive structure of `Restricted F G`: that of `C`.
See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, §6, unnumbered (p. 34).
Catalogue: rt-con-classifying-homomorphism-c-g-brpic-g-extension. -/
instance [Preadditive C] (F : D ⥤ C) (G : E ⥤ C) : Preadditive (Restricted F G) :=
  inferInstanceAs (Preadditive C)

/-- The monoidal structure of `Restricted F G`: that of `C`.
See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, §6, unnumbered (p. 34).
Catalogue: rt-con-classifying-homomorphism-c-g-brpic-g-extension. -/
instance (F : D ⥤ C) (G : E ⥤ C) : MonoidalCategory (Restricted F G) :=
  inferInstanceAs (MonoidalCategory C)

/-- The left `D`-action on `Restricted F G` through `F`: `d ⊙ₗ m = F(d) ⊗ m`.
See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, §6, unnumbered (p. 34).
Catalogue: rt-con-classifying-homomorphism-c-g-brpic-g-extension. -/
instance (F : D ⥤ C) [F.Monoidal] (G : E ⥤ C) : MonoidalLeftAction D (Restricted F G) :=
  MonoidalLeftAction.restrict (C := C) F

/-- The right `E`-action on `Restricted F G` through `G`: `m ⊙ᵣ e = m ⊗ G(e)`.
See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, §6, unnumbered (p. 34).
Catalogue: rt-con-classifying-homomorphism-c-g-brpic-g-extension. -/
instance (F : D ⥤ C) (G : E ⥤ C) [G.Monoidal] : MonoidalRightAction E (Restricted F G) :=
  MonoidalRightAction.restrict (C := C) G

/-- The `(D, E)`-bimodule structure of `Restricted F G`, middle associator the associator of `C`.
See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, §6, unnumbered (p. 34).
Catalogue: rt-con-classifying-homomorphism-c-g-brpic-g-extension. -/
instance (F : D ⥤ C) [F.Monoidal] (G : E ⥤ C) [G.Monoidal] :
    BimoduleAction D E (Restricted F G) :=
  BimoduleAction.restrict (C := C) F G

/-- The twisted regular bimodule `M_t`: `C` with `X ⊗ m = t(X) ⊗ m` on the left and the regular
right action, for a tensor autoequivalence `t` (ENO's `M_α`: `D = Vec_H`, `t = α_*`). Its actions
and middle associator agree with those of `Functor.TwistedBimodule t`.
See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, §9.1, unnumbered (p. 52).
Catalogue: rt-con-twisted-regular-bimodule-category-m-alpha-vec-h-automorphism. -/
abbrev TwistedRegular (t : C ⥤ C) := Restricted t (𝟭 C)

end Restrict

section Extension

attribute [local instance] Extension.monoidal

variable {k : Type w} [Field k] {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [Limits.HasFiniteBiproducts C] {G : Type*} [Group G] [Finite G]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D] [MonoidalCategory D]

/-- A realisation of the component `C_g` of a `G`-extension by a `D`-bimodule category `M`: a full,
faithful `D`-bimodule functor `M → C` (actions on `C` through `D ≃ C_e`) with essential image `C_g`.
See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, §6, unnumbered (p. 34).
Catalogue: rt-con-classifying-homomorphism-c-g-brpic-g-extension. -/
structure Extension.ComponentRealisation (E : Extension k C G D) (g : G) (M : Type u₃)
    [Category.{v₃} M] [MonoidalLeftAction D M] [MonoidalRightAction D M]
    [BimoduleAction D D M] where
  /-- The bimodule functor `M → C`. -/
  Φ : BimoduleFunctor D D M (Restricted E.functor E.functor)
  full : Φ.functor.Full
  faithful : Φ.functor.Faithful
  essImage_iff (X : C) : E.component g X ↔ Φ.functor.essImage X

/-- `c : G → BrPic(D)` classifies the extension: `c(g)` is (equivalent to) `C_g` as a bimodule.
See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, §6, unnumbered (p. 34).
Catalogue: rt-con-classifying-homomorphism-c-g-brpic-g-extension. -/
def Extension.IsClassifyingMap [MonoidalPreadditive D] [MonoidalLinear k D]
    (E : Extension k C G D) (c : G → PicardObj.{w, v₂, u₂, v₃, u₃} k D) : Prop :=
  ∀ g, Nonempty (E.ComponentRealisation g (c g).carrier)

variable {E : Extension k C G D} {g h f : G} {L : Type u₃} [Category.{v₃} L] [Preadditive L]
  [MonoidalLeftAction D L] [MonoidalRightAction D L] [BimoduleAction D D L] {M : Type u₄}
  [Category.{v₄} M] [Preadditive M] [MonoidalLeftAction D M] [MonoidalRightAction D M]
  [BimoduleAction D D M]

/-- `M_{g,h} : C_g ⊠_D C_h → C_{gh}`: for `B` a balanced functor out of `C_g × C_h` (`B_{g,h}` when
`B.IsTensorProduct`), the additive `Mgh` is induced by `⊗` when `B ⋙ Mgh ≅ ⊗`, compatibly with
the balancings.
See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, §6, unnumbered (p. 32,
eqs. (34)-(35)).
Catalogue: rt-con-deligne-product-comparison-functor-m-g-h-c-g-c-e-c-h-c-gh. -/
def Extension.ComponentRealisation.IsComparisonFunctor {P : Type*} [Category* P]
    [Preadditive P] (Rg : E.ComponentRealisation g L) (Rh : E.ComponentRealisation h M)
    (B : AdditiveBalancedFunctor D L M P) (Mgh : P ⥤ C) : Prop :=
  Mgh.Additive ∧ ∃ e : B.functor ⋙ (Functor.whiskeringRight M P C).obj Mgh ≅
      Rg.Φ.functor ⋙ curriedTensor C ⋙ (Functor.whiskeringLeft M C C).obj Rh.Φ.functor,
    ∀ m X n, Mgh.map (B.balancing m X n).hom ≫ (e.hom.app m).app (X ⊙ₗ n) =
      (e.hom.app (m ⊙ᵣ X)).app n ≫ δᵣ Rg.Φ.functor m X ▷ Rh.Φ.functor.obj n ≫
        (α_ (Rg.Φ.functor.obj m) (E.functor.obj X) (Rh.Φ.functor.obj n)).hom ≫
          Rg.Φ.functor.obj m ◁ μₗ Rh.Φ.functor X n

/-- `α_{f,g,h}` on generators: the associator of `C` on `C_f × C_g × C_h`, the natural isomorphism
of balanced trifunctors that descends to `M_{f,gh}(Id ⊠ M_{g,h}) ≅ M_{fg,h}(M_{f,g} ⊠ Id)`.
See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, diagram (48), eq. (49).
Catalogue: rt-con-associator-type-natural-isomorphism-f-g-h. -/
def Extension.ComponentRealisation.associator {N : Type u₅} [Category.{v₅} N]
    [MonoidalLeftAction D N] [MonoidalRightAction D N] [BimoduleAction D D N]
    (Rf : E.ComponentRealisation f L) (Rg : E.ComponentRealisation g M)
    (Rh : E.ComponentRealisation h N) :
    (Functor.whiskeringLeft₃ObjObjObj C Rf.Φ.functor Rg.Φ.functor Rh.Φ.functor).obj
        (bifunctorComp₁₂ (curriedTensor C) (curriedTensor C)) ≅
      (Functor.whiskeringLeft₃ObjObjObj C Rf.Φ.functor Rg.Φ.functor Rh.Φ.functor).obj
        (bifunctorComp₂₃ (curriedTensor C) (curriedTensor C)) :=
  (Functor.whiskeringLeft₃ObjObjObj C Rf.Φ.functor Rg.Φ.functor Rh.Φ.functor).mapIso
    (curriedAssociatorNatIso C)

end Extension

end MonoidalCategory

end CategoryTheory

namespace AddSubgroup

variable {A₁ A₂ A₃ : Type*} [AddCommGroup A₁] [AddCommGroup A₂] [AddCommGroup A₃]
  (H : AddSubgroup (A₁ × A₂)) (H' : AddSubgroup (A₂ × A₃))

/-- `H∘H'`: the pairs `((a₁, -a₂), (a₂, a₃)) ∈ H × H'`.
See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, §3.6, unnumbered.
Catalogue: rt-con-composite-subgroup-h-h-tensoring-bimodule-categories-vec-a1-. -/
def compositeSubgroup : AddSubgroup (H × H') :=
  (((AddMonoidHom.snd A₁ A₂).comp H.subtype).coprod ((AddMonoidHom.fst A₂ A₃).comp H'.subtype)).ker

/-- `H ∩ H' ⊂ A₂`: the `a` with `(0, a) ∈ H` and `(a, 0) ∈ H'`.
See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, §3.6, unnumbered.
Catalogue: rt-con-composite-subgroup-h-h-tensoring-bimodule-categories-vec-a1-. -/
def middleInter : AddSubgroup A₂ :=
  H.comap (AddMonoidHom.inr A₁ A₂) ⊓ H'.comap (AddMonoidHom.inl A₂ A₃)

/-- The antidiagonal embedding `H ∩ H' → H∘H'`, `h ↦ ((0, -h), (h, 0))`.
See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, §3.6, unnumbered.
Catalogue: rt-con-composite-subgroup-h-h-tensoring-bimodule-categories-vec-a1-. -/
def middleInterToComposite : middleInter H H' →+ compositeSubgroup H H' where
  toFun h := ⟨(⟨(0, -h.1), by simpa using H.neg_mem h.2.1⟩, ⟨(h.1, 0), h.2.2⟩),
    by simp only [compositeSubgroup, AddMonoidHom.mem_ker, AddMonoidHom.coprod_apply,
      AddMonoidHom.coe_comp, AddMonoidHom.coe_snd, coe_subtype, Function.comp_apply,
      AddMonoidHom.coe_fst, neg_add_cancel]⟩
  map_zero' := Subtype.ext <| Prod.ext (Subtype.ext <| Prod.ext rfl neg_zero) (Subtype.ext rfl)
  map_add' a b := Subtype.ext <| Prod.ext (Subtype.ext <| Prod.ext (add_zero 0).symm (neg_add _ _))
    (Subtype.ext <| Prod.ext rfl (add_zero 0).symm)

/-- A skew-symmetric bicharacter on `H` with values in `T`, written additively: a biadditive map
`ψ` with `ψ h h = 0` for every `h` (the source's `b(x, x) = 1`).
See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, §2.4, unnumbered.
Catalogue: rt-con-merged-subgroup-bicharacter-attached-pair. -/
abbrev SkewBicharacter (H : Type*) [AddCommGroup H] (T : Type*) [AddCommGroup T] : Type _ :=
  {ψ : H →+ H →+ T // ∀ h, ψ h h = 0}

variable {A : Type*} [AddCommGroup A] (H₁ H₂ : AddSubgroup A) {T : Type*} [AddCommGroup T]
  (ψ₁ : SkewBicharacter H₁ T) (ψ₂ : SkewBicharacter H₂ T)

/-- `(H₁ ∩ H₂)^⊥ ⊂ H₁ ⊕ H₂`: orthogonal under `ψ₁ × ψ₂` to the antidiagonal `{(-h, h)}`, which is
the kernel of `(h₁, h₂) ↦ h₁ + h₂`; `ψ₁`, `ψ₂` are skew-symmetric bicharacters.
See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, §3.5, unnumbered.
Catalogue: rt-con-merged-subgroup-bicharacter-attached-pair. -/
def antidiagonalOrthogonal : AddSubgroup (H₁ × H₂) :=
  (AddMonoidHom.pi fun d : (H₁.subtype.coprod H₂.subtype).ker =>
    (ψ₁.1.flip d.1.1).comp (AddMonoidHom.fst H₁ H₂) +
      (ψ₂.1.flip d.1.2).comp (AddMonoidHom.snd H₁ H₂)).ker

/-- The merged subgroup `H ⊂ H₁ + H₂`: the image of `(H₁ ∩ H₂)^⊥` under `(h₁, h₂) ↦ h₁ + h₂`.
See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, §3.5, unnumbered.
Catalogue: rt-con-merged-subgroup-bicharacter-attached-pair. -/
def mergedSubgroup : AddSubgroup A :=
  (antidiagonalOrthogonal H₁ H₂ ψ₁ ψ₂).map (H₁.subtype.coprod H₂.subtype)

/-- The map `(h₁, h₂) ↦ h₁ + h₂` from `(H₁ ∩ H₂)^⊥` onto the merged subgroup `H`.
See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, §3.5, unnumbered
(auxiliary; the printed notion is the descended bicharacter `ψ`).
Catalogue: rt-con-merged-subgroup-bicharacter-attached-pair. -/
def orthSum : antidiagonalOrthogonal H₁ H₂ ψ₁ ψ₂ →+ mergedSubgroup H₁ H₂ ψ₁ ψ₂ :=
  (H₁.subtype.coprod H₂.subtype).addSubgroupMap (antidiagonalOrthogonal H₁ H₂ ψ₁ ψ₂)

/-- The bicharacter `(ψ₁ × ψ₂)|(H₁ ∩ H₂)^⊥`, `(u, v) ↦ ψ₁ u₁ v₁ + ψ₂ u₂ v₂`.
See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, §3.5, unnumbered
(auxiliary; the printed notion is the descended bicharacter `ψ`).
Catalogue: rt-con-merged-subgroup-bicharacter-attached-pair. -/
def orthForm :
    antidiagonalOrthogonal H₁ H₂ ψ₁ ψ₂ →+ antidiagonalOrthogonal H₁ H₂ ψ₁ ψ₂ →+ T :=
  AddMonoidHom.mk' (fun u => AddMonoidHom.mk' (fun v => ψ₁.1 u.1.1 v.1.1 + ψ₂.1 u.1.2 v.1.2)
    (fun a b => by
      simp only [coe_add, Prod.fst_add, Prod.snd_add, map_add]
      abel))
    (fun a b => by
      ext v
      simp only [AddMonoidHom.mk'_apply, AddMonoidHom.add_apply, coe_add, Prod.fst_add,
        Prod.snd_add, map_add]
      abel)

/-- The descended bicharacter `ψ` on `H`: the bicharacter `(ψ₁ × ψ₂)|(H₁ ∩ H₂)^⊥` descends along
the surjection `(h₁, h₂) ↦ h₁ + h₂` onto `H`, whose kernel is killed by it on the right (the
definition of `(H₁ ∩ H₂)^⊥`) and on the left (skew-symmetry of `ψ₁`, `ψ₂`); the descended
bicharacter is again skew-symmetric.
See more: Etingof–Nikshych–Ostrik, Fusion categories and homotopy theory, §3.5, unnumbered.
Catalogue: rt-con-merged-subgroup-bicharacter-attached-pair. -/
noncomputable def mergedBicharacter : SkewBicharacter (mergedSubgroup H₁ H₂ ψ₁ ψ₂) T :=
  have hs : Function.Surjective (orthSum H₁ H₂ ψ₁ ψ₂) :=
    AddMonoidHom.addSubgroupMap_surjective _ _
  have hr : ∀ u, (orthSum H₁ H₂ ψ₁ ψ₂).ker ≤ (orthForm H₁ H₂ ψ₁ ψ₂ u).ker := fun u d hd =>
    AddMonoidHom.mem_ker.2 (congrFun (AddMonoidHom.mem_ker.1 u.2)
      ⟨d.1, AddMonoidHom.mem_ker.2 (congrArg Subtype.val (AddMonoidHom.mem_ker.1 hd))⟩)
  have skew : ∀ {H : AddSubgroup A} (ψ : SkewBicharacter H T) (a b : H), ψ.1 a b = -ψ.1 b a :=
    fun ψ a b => by
      have h := ψ.2 (a + b)
      simp only [map_add, AddMonoidHom.add_apply, ψ.2 a, ψ.2 b, zero_add, add_zero] at h
      exact eq_neg_of_add_eq_zero_right h
  have hl : ∀ d ∈ (orthSum H₁ H₂ ψ₁ ψ₂).ker, ∀ v, orthForm H₁ H₂ ψ₁ ψ₂ d v = 0 :=
    fun d hd v => by
      have h0 : ψ₁.1 v.1.1 d.1.1 + ψ₂.1 v.1.2 d.1.2 = 0 := AddMonoidHom.mem_ker.1 (hr v hd)
      show ψ₁.1 d.1.1 v.1.1 + ψ₂.1 d.1.2 v.1.2 = 0
      rw [skew ψ₁, skew ψ₂, ← neg_add, h0, neg_zero]
  let G : antidiagonalOrthogonal H₁ H₂ ψ₁ ψ₂ →+ mergedSubgroup H₁ H₂ ψ₁ ψ₂ →+ T :=
    AddMonoidHom.mk' (fun u => (orthSum H₁ H₂ ψ₁ ψ₂).liftOfSurjective hs ⟨_, hr u⟩)
      (fun u u' => by
        refine AddMonoidHom.ext fun x => ?_
        obtain ⟨v, rfl⟩ := hs x
        simp only [AddMonoidHom.liftOfSurjective, AddMonoidHom.liftOfRightInverse_comp_apply,
          map_add, AddMonoidHom.add_apply])
  ⟨(orthSum H₁ H₂ ψ₁ ψ₂).liftOfSurjective hs ⟨G, fun d hd =>
      AddMonoidHom.mem_ker.2 (AddMonoidHom.ext fun x => by
        obtain ⟨v, rfl⟩ := hs x
        simp only [G, AddMonoidHom.mk'_apply, AddMonoidHom.liftOfSurjective,
          AddMonoidHom.liftOfRightInverse_comp_apply, AddMonoidHom.zero_apply]
        exact hl d hd v)⟩,
    fun x => by
      obtain ⟨u, rfl⟩ := hs x
      simp only [G, AddMonoidHom.mk'_apply, AddMonoidHom.liftOfSurjective,
        AddMonoidHom.liftOfRightInverse_comp_apply]
      show ψ₁.1 u.1.1 u.1.1 + ψ₂.1 u.1.2 u.1.2 = 0
      rw [ψ₁.2, ψ₂.2, add_zero]⟩

end AddSubgroup
