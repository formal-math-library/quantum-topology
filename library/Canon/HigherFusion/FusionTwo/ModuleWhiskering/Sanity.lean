import Canon.HigherFusion.FusionTwo.ModuleWhiskering
import Canon.HigherFusion.FusionTwo.EndTensor
import Canon.Lemmas.HigherFusion.FusionTwo.Module.AssociatorNatural
import Canon.Lemmas.HigherFusion.FusionTwo.Module.ChaoticEndo
import Canon.Lemmas.HigherFusion.FusionTwo.Module.DiscScaled
import Canon.Lemmas.HigherFusion.FusionTwo.Module.WhiskerModifications
import Canon.Lemmas.HigherFusion.FusionTwo.Module.WhiskerUnit

/-!
# Tests of whiskered module transformations

In the chaotic bicategory of the skew sum the image of a component is seen, and on the regular
module of `DiscDeloop G A` whiskering keeps the cochain of the comparison. In general the
underlying components are `G(θ_m)` and `θ_{F(m)}`, as for transformations of pseudofunctors.
Whiskering by an identity gives back the transformation, and whiskering respects identities and
composites, with the constraints of the module 2-functor as components of the comparison. Along a
functor with constraints `d` and `-d` the comparison of an image gains `d (c + m) - d m`, and
that of a restricted transformation with squares `d - d'` gains `d (c + m) - d' (c + m)`. The two
whiskerings interchange, and whiskering by a composite is whiskering twice.
-/

namespace HigherFusion.ModuleWhiskeringSanity

open CategoryTheory Bicategory DiscDeloop DiscBase
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

universe w₁ v₁ u₁ w₂ v₂ u₂ w₃ v₃ u₃ w₄ v₄ u₄

section Laws

open ModuleTwoFunctor

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {N : Type u₃} [Bicategory.{w₃, v₃} N]
  {P : Type u₄} [Bicategory.{w₄, v₄} P]
  {A : ModuleTwoCategory MC M} {B : ModuleTwoCategory MC N} {D : ModuleTwoCategory MC P}

/-- The comparison of a composite, as a pasting. -/
private theorem comp_hom {F F' F'' : ModuleTwoFunctor A B} (θ : F ⟶ F') (φ : F' ⟶ F'')
    (c : C) (m : M) :
    ((θ ≫ φ).comparison c m).hom =
      (pasteNat (θ.comparison c m) (φ.comparison c m)).hom ≫
        (B.mergeRight c (θ.trans.app m) (φ.trans.app m)).hom ▷ F''.χApp c m := by
  simp [comp_comparison, Transformation.compComparison, pasteNat, ActionData.mergeRight]
  rfl

/-- The image under the identity is `θ`: it has its components, and its comparison is that of
`θ`, up to the unitors of `χ`. -/
theorem postWhisker_id {F F' : ModuleTwoFunctor A B} (θ : F ⟶ F') (c : C) (m : M) :
    (θ.postWhisker (ModuleTwoFunctor.id B)).trans.app m = θ.trans.app m ∧
      ((θ.postWhisker (ModuleTwoFunctor.id B)).comparison c m).hom ≫
          B.actHom (𝟙 c) (θ.trans.app m) ◁ (rightUnitχIso F' c m).hom =
        (rightUnitχIso F c m).hom ▷ θ.trans.app (A.actObj c m) ≫ (θ.comparison c m).hom :=
  ⟨rfl, postComparison_id θ c m⟩

/-- The restriction along the identity is `θ`: it has its components, and its comparison is that
of `θ`, up to the unit constraint in `χ`. -/
theorem preWhisker_id {G G' : ModuleTwoFunctor A B} (θ : G ⟶ G') (c : C) (m : M) :
    (Transformation.preWhisker (ModuleTwoFunctor.id A) θ).trans.app m = θ.trans.app m ∧
      ((Transformation.preWhisker (ModuleTwoFunctor.id A) θ).comparison c m).hom ≫
          B.actHom (𝟙 c) (θ.trans.app m) ◁ (leftUnitχIso G' c m).hom =
        (leftUnitχIso G c m).hom ▷ θ.trans.app (A.actObj c m) ≫ (θ.comparison c m).hom :=
  ⟨rfl, preComparison_id θ c m⟩

/-- The image of an identity is an identity, by the unit constraint of `G`. -/
theorem postWhisker_identity (F : ModuleTwoFunctor A B) (G : ModuleTwoFunctor B D) :
    ∃ e : Iso (C := F.comp G ⟶ F.comp G) ((𝟙 F : F ⟶ F).postWhisker G) (𝟙 (F.comp G)),
      ∀ m, e.hom.1.as.app m = (G.mapId (F.obj m)).hom :=
  ⟨ModuleTwoFunctor.isoMk (θ := ((𝟙 F : F ⟶ F).postWhisker G : F.comp G ⟶ F.comp G))
    (postWhiskerId F.toPseudofunctor G.toPseudofunctor)
    fun c m => (postWhiskerId_mem F G c m).trans rfl, fun _ => rfl⟩

/-- The restriction of an identity is an identity. -/
theorem preWhisker_identity (F : ModuleTwoFunctor A B) (G : ModuleTwoFunctor B D) :
    ∃ e : Iso (C := F.comp G ⟶ F.comp G) (Transformation.preWhisker F (𝟙 G : G ⟶ G))
        (𝟙 (F.comp G)),
      ∀ m, e.hom.1.as.app m = 𝟙 (𝟙 (G.obj (F.obj m))) :=
  ⟨ModuleTwoFunctor.isoMk (θ := (Transformation.preWhisker F (𝟙 G : G ⟶ G) :
      F.comp G ⟶ F.comp G)) (preWhiskerId F.toPseudofunctor G.toPseudofunctor) fun c m => by
    change compχApp F G c m ◁ 𝟙 (𝟙 _) ≫ (idComparison (F.comp G) c m).hom =
      (preComparison F (𝟙 G : G ⟶ G) c m).hom ≫
        D.act.map₂ (𝟙 (𝟙 c ×ₘ 𝟙 (G.obj (F.obj m)))) ▷ compχApp F G c m
    rw [preWhiskerId_mem, D.act.map₂_id, id_whiskerRight, whiskerLeft_id]
    exact (Category.id_comp _).trans (Category.comp_id _).symm, fun _ => rfl⟩

/-- The image of a composite is the composite of the images, by the composition constraint. -/
theorem postWhisker_comp {F F' F'' : ModuleTwoFunctor A B} (θ : F ⟶ F') (θ' : F' ⟶ F'')
    (G : ModuleTwoFunctor B D) :
    ∃ e : Iso (C := F.comp G ⟶ F''.comp G) ((θ ≫ θ').postWhisker G)
        ((θ.postWhisker G : F.comp G ⟶ F'.comp G) ≫ θ'.postWhisker G),
      ∀ m, e.hom.1.as.app m = (G.mapComp (θ.trans.app m) (θ'.trans.app m)).hom :=
  ⟨ModuleTwoFunctor.isoMk (θ := ((θ ≫ θ').postWhisker G : F.comp G ⟶ F''.comp G))
    (postWhiskerComp θ.trans θ'.trans G.toPseudofunctor) fun c m => by
    rw [comp_hom]
    exact postWhiskerComp_mem θ θ' G c m, fun _ => rfl⟩

/-- The restriction of a composite is the composite of the restrictions. -/
theorem preWhisker_comp (F : ModuleTwoFunctor A B) {G G' G'' : ModuleTwoFunctor B D}
    (φ : G ⟶ G') (φ' : G' ⟶ G'') :
    ∃ e : Iso (C := F.comp G ⟶ F.comp G'') (Transformation.preWhisker F (φ ≫ φ'))
        ((Transformation.preWhisker F φ : F.comp G ⟶ F.comp G') ≫ Transformation.preWhisker F φ'),
      ∀ m, e.hom.1.as.app m = 𝟙 (φ.trans.app (F.obj m) ≫ φ'.trans.app (F.obj m)) :=
  ⟨ModuleTwoFunctor.isoMk (θ := (Transformation.preWhisker F (φ ≫ φ') : F.comp G ⟶ F.comp G''))
    (preWhiskerComp F.toPseudofunctor φ.trans φ'.trans) fun c m => by
    change compχApp F G c m ◁ 𝟙 _ ≫ _ =
      (preComparison F (φ ≫ φ') c m).hom ≫
        D.act.map₂ (𝟙 (𝟙 c ×ₘ (φ.trans.app (F.obj m) ≫ φ'.trans.app (F.obj m)))) ▷
          compχApp F G'' c m
    rw [preWhiskerComp_mem, D.act.map₂_id, id_whiskerRight, whiskerLeft_id, comp_hom]
    exact (Category.id_comp _).trans (Category.comp_id _).symm, fun _ => rfl⟩

/-- An image and a restriction interchange up to an invertible module modification, whose
components are the squares of the second transformation. -/
theorem interchange_law {F F' : ModuleTwoFunctor A B} {G G' : ModuleTwoFunctor B D} (θ : F ⟶ F')
    (φ : G ⟶ G') :
    ∃ e : Iso (C := F.comp G ⟶ F'.comp G')
        ((θ.postWhisker G : F.comp G ⟶ F'.comp G) ≫ Transformation.preWhisker F' φ)
        ((Transformation.preWhisker F φ : F.comp G ⟶ F.comp G') ≫ θ.postWhisker G'),
      ∀ m, e.hom.1.as.app m = (φ.trans.naturality (θ.trans.app m)).hom :=
  ⟨interchangeIso θ φ, fun _ => rfl⟩

end Laws

section Composites

open ModuleTwoFunctor

universe w₅ v₅ u₅

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {N : Type u₃} [Bicategory.{w₃, v₃} N]
  {P : Type u₄} [Bicategory.{w₄, v₄} P] {Q : Type u₅} [Bicategory.{w₅, v₅} Q]
  {A : ModuleTwoCategory MC M} {B : ModuleTwoCategory MC N} {D : ModuleTwoCategory MC P}
  {R : ModuleTwoCategory MC Q}

/-- The image under a composite is the image of the image: the components agree, and so do the
comparisons, read through the two bracketings of `χ`. -/
theorem postWhisker_composite {E E' : ModuleTwoFunctor A B} (σ : Transformation E E')
    (F : ModuleTwoFunctor B D) (G : ModuleTwoFunctor D R) (c : C) (m : M) :
    ((σ.postWhisker F).postWhisker G).trans.app m = (σ.postWhisker (F.comp G)).trans.app m ∧
      (((σ.postWhisker F).postWhisker G).comparison c m).hom ≫
          R.actHom (𝟙 c) (G.map (F.map (σ.trans.app m))) ◁ (assocχIso E' F G c m).hom =
        (assocχIso E F G c m).hom ▷ G.map (F.map (σ.trans.app (A.actObj c m))) ≫
          ((σ.postWhisker (F.comp G)).comparison c m).hom :=
  ⟨rfl, postComparison_bracketing σ F G c m⟩

/-- The restriction along a composite is the restriction of the restriction. -/
theorem preWhisker_composite (E : ModuleTwoFunctor A B) (F : ModuleTwoFunctor B D)
    {G G' : ModuleTwoFunctor D R} (υ : Transformation G G') (c : C) (m : M) :
    (Transformation.preWhisker (E.comp F) υ).trans.app m =
        (Transformation.preWhisker E (Transformation.preWhisker F υ)).trans.app m ∧
      ((Transformation.preWhisker (E.comp F) υ).comparison c m).hom ≫
          R.actHom (𝟙 c) (υ.trans.app (F.obj (E.obj m))) ◁ (assocχIso E F G' c m).hom =
        (assocχIso E F G c m).hom ▷ υ.trans.app (F.obj (E.obj (A.actObj c m))) ≫
          ((Transformation.preWhisker E (Transformation.preWhisker F υ)).comparison c m).hom :=
  ⟨rfl, preComparison_bracketing E F υ c m⟩

/-- The image of a restriction is the restriction of the image. -/
theorem postWhisker_preWhisker (E : ModuleTwoFunctor A B) {F F' : ModuleTwoFunctor B D}
    (τ : Transformation F F') (G : ModuleTwoFunctor D R) (c : C) (m : M) :
    ((Transformation.preWhisker E τ).postWhisker G).trans.app m =
        (Transformation.preWhisker E (τ.postWhisker G)).trans.app m ∧
      (((Transformation.preWhisker E τ).postWhisker G).comparison c m).hom ≫
          R.actHom (𝟙 c) (G.map (τ.trans.app (E.obj m))) ◁ (assocχIso E F' G c m).hom =
        (assocχIso E F G c m).hom ▷ G.map (τ.trans.app (E.obj (A.actObj c m))) ≫
          ((Transformation.preWhisker E (τ.postWhisker G)).comparison c m).hom :=
  ⟨rfl, prePostComparison_bracketing E τ G c m⟩

end Composites

section Components

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {N : Type u₃} [Bicategory.{w₃, v₃} N]
  {P : Type u₄} [Bicategory.{w₄, v₄} P]
  {A : ModuleTwoCategory MC M} {B : ModuleTwoCategory MC N} {D : ModuleTwoCategory MC P}

/-- The component of `Gθ` at `m` is `G(θ_m)`. -/
theorem postWhisker_app {F F' : ModuleTwoFunctor A B}
    (θ : ModuleTwoFunctor.Transformation F F') (G : ModuleTwoFunctor B D) (m : M) :
    (θ.postWhisker G).trans.app m = G.map (θ.trans.app m) :=
  rfl

/-- The component of `θF` at `m` is `θ_{F(m)}`. -/
theorem preWhisker_app (F : ModuleTwoFunctor A B) {G G' : ModuleTwoFunctor B D}
    (θ : ModuleTwoFunctor.Transformation G G') (m : M) :
    (ModuleTwoFunctor.Transformation.preWhisker F θ).trans.app m = θ.trans.app (F.obj m) :=
  rfl

end Components

section Discrete

variable {G A : Type} [AddMonoid G] [AddCommGroup A] {f : G → G → G → G → A}
  {hf : ∀ a b c d e : G, f b c d e + f a (b + c) d e + f a b c (d + e) =
      f a b c d + f a b (c + d) e + f (a + b) c d e}
  {h₂ : ∀ a c d : G, f a 0 c d = 0} {h₃ : ∀ a b d : G, f a b 0 d = 0}
  {q q' q'' : G → G → G → A} {r r' r'' : G → A}
  {hq : ∀ a b c m, q b c m + q a (b + c) m = q a b (c + m) + q (a + b) c m}
  {hr : ∀ a m, q a 0 m = r m}
  {hq' : ∀ a b c m, q' b c m + q' a (b + c) m = q' a b (c + m) + q' (a + b) c m}
  {hr' : ∀ a m, q' a 0 m = r' m}

set_option backward.isDefEq.respectTransparency false in
/-- The image of a transformation keeps its comparison. -/
theorem postWhisker_comparison (φ : G →+ A) (c m : DiscDeloop G A) :
    val A (((DiscEndo.additive f hf h₂ h₃ φ).postWhisker
      (DiscEndo.endo f hf h₂ h₃ q r hq hr)).comparison c m).hom = φ c.pt := by
  simp [ModuleTwoFunctor.Transformation.postWhisker, ModuleTwoFunctor.postComparison,
    DiscEndo.additive, DiscEndo.endo_obj]

set_option backward.isDefEq.respectTransparency false in
/-- The restriction of a transformation keeps its comparison. -/
theorem preWhisker_comparison (φ : G →+ A) (c m : DiscDeloop G A) :
    val A ((ModuleTwoFunctor.Transformation.preWhisker (DiscEndo.endo f hf h₂ h₃ q r hq hr)
      (DiscEndo.additive f hf h₂ h₃ φ)).comparison c m).hom = φ c.pt := by
  simp [ModuleTwoFunctor.Transformation.preWhisker, ModuleTwoFunctor.preComparison,
    DiscEndo.additive, DiscEndo.endo_obj]

set_option backward.isDefEq.respectTransparency false in
/-- Along constraints `d` and `-d` the image gains the inverse square `d (c + m) - d m` of `χ`;
the composition constraints cancel. -/
theorem postWhisker_scaled (d : G → A) (φ : G →+ A) (c m : DiscDeloop G A) :
    val A (((DiscEndo.additive f hf h₂ h₃ φ).postWhisker
      (DiscScaled.endo f hf h₂ h₃ d)).comparison c m).hom = φ c.pt + (d (c.pt + m.pt) - d m.pt) := by
  simp [ModuleTwoFunctor.Transformation.postWhisker, ModuleTwoFunctor.postComparison,
    DiscEndo.additive, DiscEndo.endo_obj, DiscScaled.endo]
  abel

set_option backward.isDefEq.respectTransparency false in
/-- A transformation with squares `d - d'` restricted along a functor with constraint `e` gains the
square `d (c + m) - d' (c + m)` at the 1-cell `χ` of that functor. -/
theorem preWhisker_scaled (e d d' : G → A) (φ : G →+ A) (c m : DiscDeloop G A) :
    val A ((ModuleTwoFunctor.Transformation.preWhisker (DiscScaled.endo f hf h₂ h₃ e)
      (DiscScaled.trans f hf h₂ h₃ d d' φ)).comparison c m).hom =
        φ c.pt + (d (c.pt + m.pt) - d' (c.pt + m.pt)) := by
  simp [ModuleTwoFunctor.Transformation.preWhisker, ModuleTwoFunctor.preComparison]
  simp only [DiscEndo.regular_actObj, DiscScaled.endo_obj]
  abel

set_option backward.isDefEq.respectTransparency false in
/-- The image of that transformation under a functor with constraint `e` gains
`e (c + m) - e m`, whatever its own squares are. -/
theorem postWhisker_scaled_trans (e d d' : G → A) (φ : G →+ A) (c m : DiscDeloop G A) :
    val A (((DiscScaled.trans f hf h₂ h₃ d d' φ).postWhisker
      (DiscScaled.endo f hf h₂ h₃ e)).comparison c m).hom =
        φ c.pt + (e (c.pt + m.pt) - e m.pt) := by
  simp [ModuleTwoFunctor.Transformation.postWhisker, ModuleTwoFunctor.postComparison]
  simp only [DiscEndo.regular_actObj, DiscScaled.endo_obj]
  abel

/-- An endotransformation of the functor with constraint `e`, whiskered by that functor: the image
gains `e (c + m) - e m` and the restriction nothing, so the two differ. -/
theorem whisker_self (e : G → A) (φ : G →+ A) (c m : DiscDeloop G A) :
    val A (((DiscScaled.trans f hf h₂ h₃ e e φ).postWhisker
      (DiscScaled.endo f hf h₂ h₃ e)).comparison c m).hom =
        φ c.pt + (e (c.pt + m.pt) - e m.pt) ∧
      val A ((ModuleTwoFunctor.Transformation.preWhisker (DiscScaled.endo f hf h₂ h₃ e)
        (DiscScaled.trans f hf h₂ h₃ e e φ)).comparison c m).hom = φ c.pt :=
  ⟨postWhisker_scaled_trans e e e φ c m,
    (preWhisker_scaled e e e φ c m).trans (by rw [sub_self, add_zero])⟩

/-- Whiskering by a functor with `ω = q` does not trivialise a transformation. -/
theorem postWhisker_injective {φ φ' : G →+ A}
    (e : (DiscEndo.additive f hf h₂ h₃ φ).postWhisker (DiscEndo.endo f hf h₂ h₃ q r hq hr) =
      (DiscEndo.additive f hf h₂ h₃ φ').postWhisker (DiscEndo.endo f hf h₂ h₃ q r hq hr)) :
    φ = φ' := by
  ext g
  have h := congrArg (fun θ => val A
    (ModuleTwoFunctor.Transformation.comparison θ ⟨g⟩ ⟨0⟩).hom) e
  simpa [postWhisker_comparison] using h

end Discrete

/-- On `ℤ/2`, with squares `m ↦ m` and comparison `0`, the restricted comparison at `(1, 0)` is
`1`, and so is that of an image of the zero transformation under the functor with constraint
`m ↦ m`. -/
theorem whisker_of_zmod_two :
    let I : ZMod 2 → ZMod 2 := fun m => m
    let O : ZMod 2 → ZMod 2 := fun _ => 0
    let f₀ : ZMod 2 → ZMod 2 → ZMod 2 → ZMod 2 → ZMod 2 := fun _ _ _ _ => 0
    val (ZMod 2) ((ModuleTwoFunctor.Transformation.preWhisker
        (DiscScaled.endo f₀ (fun _ _ _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) O)
        (DiscScaled.trans f₀ (fun _ _ _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) I O 0)
        ).comparison ⟨1⟩ ⟨0⟩).hom = 1 ∧
      val (ZMod 2) (((DiscScaled.trans f₀ (fun _ _ _ _ _ => rfl) (fun _ _ _ => rfl)
        (fun _ _ _ => rfl) O O 0).postWhisker
          (DiscScaled.endo f₀ (fun _ _ _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) I)
        ).comparison ⟨1⟩ ⟨0⟩).hom = 1 :=
  ⟨(preWhisker_scaled _ _ _ _ _ _).trans (by decide),
    (postWhisker_scaled_trans _ _ _ _ _ _).trans (by decide)⟩

section Chaotic

open ChaoticEndo

variable {φ φ' : ℕ → ℕ} {x x' : ℕ}

/-- The component of `Gθ` is the image of that of `θ`. -/
theorem postWhisker_component (ψ : ℕ → ℕ) (z y : ℕ) (m : Skew) :
    num (((ChaoticEndo.trans (φ := φ) (φ' := φ') (x := x) (x' := x') y).postWhisker
      (endo ψ z)).trans.app m) = ψ y := rfl

/-- The component of `θF` is that of `θ`. -/
theorem preWhisker_component (ψ : ℕ → ℕ) (z y : ℕ) (m : Skew) :
    num ((ModuleTwoFunctor.Transformation.preWhisker (endo ψ z)
      (ChaoticEndo.trans (φ := φ) (φ' := φ') (x := x) (x' := x') y)).trans.app m) = y := rfl

end Chaotic

end HigherFusion.ModuleWhiskeringSanity
