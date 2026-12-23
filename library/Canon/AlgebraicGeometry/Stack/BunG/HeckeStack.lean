import Canon.AlgebraicGeometry.Stack.BunG.UniformizationMap
import Canon.RepresentationTheory.GeometricLanglands.Hecke.Functor
import Canon.RepresentationTheory.GeometricLanglands.Hecke.Stratification
import Canon.RepresentationTheory.GeometricLanglands.Vanishing.QTowerLocal
import Canon.RepresentationTheory.GeometricLanglands.Vanishing.Modification

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory

namespace AlgebraicGeometry

section Torsor

variable {Z : Scheme.{u}} {𝒢 : Over Z} [GrpObj 𝒢]

variable (𝒢) in
/-- A `𝒢`-space over `U`: `E → U` with a `𝒢`-action (`ModObj`) over `U` (a torsor restricted to
`U`).
See more: agkrrv-restricted-variation, §20.5.5, unnumbered.
See more: beilinson-drinfeld-hitchin, §5.2.1, §5.2.2(i).
See more: frenkel-lectures-langlands-cft, §6.1, p. 64, prose.
See more: ginzburg-perverse-loop-group, §1.5, prose.
Catalogue: rt-con-hecke-stack. -/
structure Scheme.EquivariantOver (U : Over Z) where
  /-- The total space `E`. -/ tot : Over Z
  [modObj : ModObj 𝒢 tot]
  /-- `E → U`. -/ proj : tot ⟶ U
  smul_proj : ModObj.smul (M := 𝒢) (X := tot) ≫ proj = snd 𝒢 tot ≫ proj
attribute [instance] Scheme.EquivariantOver.modObj

/-- A map of `𝒢`-spaces over `U`: over `U` and equivariant.
See more: agkrrv-restricted-variation, §20.5.5, unnumbered.
See more: beilinson-drinfeld-hitchin, §5.2.1, §5.2.2(i).
See more: frenkel-lectures-langlands-cft, §6.1, p. 64, prose.
See more: ginzburg-perverse-loop-group, §1.5, prose.
Catalogue: rt-con-hecke-stack. -/
@[ext]
structure Scheme.EquivariantOver.Hom {U : Over Z} (E F : Scheme.EquivariantOver 𝒢 U) where
  /-- The map of total spaces. -/ hom : E.tot ⟶ F.tot
  [isModHom : IsModHom 𝒢 hom]
  hom_proj : hom ≫ F.proj = E.proj
attribute [instance] Scheme.EquivariantOver.Hom.isModHom

/-- `𝒢`-spaces over `U` and their maps form a category.
See more: agkrrv-restricted-variation, §20.5.5, unnumbered.
See more: beilinson-drinfeld-hitchin, §5.2.1, §5.2.2(i).
See more: frenkel-lectures-langlands-cft, §6.1, p. 64, prose.
See more: ginzburg-perverse-loop-group, §1.5, prose.
Catalogue: rt-con-hecke-stack. -/
instance {U : Over Z} : Category (Scheme.EquivariantOver 𝒢 U) where
  Hom := Scheme.EquivariantOver.Hom
  id E := ⟨𝟙 _, Category.id_comp _⟩
  comp f g := ⟨f.hom ≫ g.hom, by rw [Category.assoc, g.hom_proj, f.hom_proj]⟩
  id_comp f := Scheme.EquivariantOver.Hom.ext (Category.id_comp _)
  comp_id f := Scheme.EquivariantOver.Hom.ext (Category.comp_id _)
  assoc f g h := Scheme.EquivariantOver.Hom.ext (Category.assoc _ _ _)

/-- A map of `𝒢`-torsors over `Y`: a `𝒢`-equivariant map over `Y` (an isomorphism).
See more: agkrrv-restricted-variation, §20.5.5, unnumbered.
See more: beilinson-drinfeld-hitchin, §5.2.1, §5.2.2(i).
See more: frenkel-lectures-langlands-cft, §6.1, p. 64, prose.
See more: ginzburg-perverse-loop-group, §1.5, prose.
Catalogue: rt-con-hecke-stack. -/
@[ext]
structure Scheme.Torsor.Hom {Y : Over Z} (P Q : Scheme.Torsor 𝒢 Y) where
  /-- The map of total spaces. -/ hom : P.tot ⟶ Q.tot
  [isModHom : IsModHom 𝒢 hom]
  hom_proj : hom ≫ Q.proj = P.proj
attribute [instance] Scheme.Torsor.Hom.isModHom

/-- `𝒢`-torsors over `Y` form a category (`Bun_𝒢(T)` for `Y = X_T`).
See more: agkrrv-restricted-variation, §20.5.5, unnumbered.
See more: beilinson-drinfeld-hitchin, §5.2.1, §5.2.2(i).
See more: frenkel-lectures-langlands-cft, §6.1, p. 64, prose.
See more: ginzburg-perverse-loop-group, §1.5, prose.
Catalogue: rt-con-hecke-stack. -/
instance {Y : Over Z} : Category (Scheme.Torsor 𝒢 Y) where
  Hom := Scheme.Torsor.Hom
  id P := ⟨𝟙 _, Category.id_comp _⟩
  comp f g := ⟨f.hom ≫ g.hom, by rw [Category.assoc, g.hom_proj, f.hom_proj]⟩
  id_comp f := Scheme.Torsor.Hom.ext (Category.id_comp _)
  comp_id f := Scheme.Torsor.Hom.ext (Category.comp_id _)
  assoc f g h := Scheme.Torsor.Hom.ext (Category.assoc _ _ _)

/-- The underlying map of an identity.
See more: agkrrv-restricted-variation, §20.5.5, unnumbered.
See more: beilinson-drinfeld-hitchin, §5.2.1, §5.2.2(i).
Catalogue: rt-con-hecke-stack. -/
@[simp] lemma Scheme.Torsor.id_hom {Y : Over Z} (P : Scheme.Torsor 𝒢 Y) :
    (𝟙 P : P ⟶ P).hom = 𝟙 P.tot := rfl
/-- The underlying map of a composite.
See more: agkrrv-restricted-variation, §20.5.5, unnumbered.
See more: beilinson-drinfeld-hitchin, §5.2.1, §5.2.2(i).
Catalogue: rt-con-hecke-stack. -/
@[simp] lemma Scheme.Torsor.comp_hom {Y : Over Z} {P Q R : Scheme.Torsor 𝒢 Y} (f : P ⟶ Q)
    (g : Q ⟶ R) : (f ≫ g).hom = f.hom ≫ g.hom := rfl
/-- The underlying map of an identity.
See more: agkrrv-restricted-variation, §20.5.5, unnumbered.
See more: beilinson-drinfeld-hitchin, §5.2.1, §5.2.2(i).
Catalogue: rt-con-hecke-stack. -/
@[simp] lemma Scheme.EquivariantOver.id_hom {U : Over Z} (E : Scheme.EquivariantOver 𝒢 U) :
    (𝟙 E : E ⟶ E).hom = 𝟙 E.tot := rfl
/-- The underlying map of a composite.
See more: agkrrv-restricted-variation, §20.5.5, unnumbered.
See more: beilinson-drinfeld-hitchin, §5.2.1, §5.2.2(i).
Catalogue: rt-con-hecke-stack. -/
@[simp] lemma Scheme.EquivariantOver.comp_hom {U : Over Z} {E F G : Scheme.EquivariantOver 𝒢 U}
    (f : E ⟶ F) (g : F ⟶ G) : (f ≫ g).hom = f.hom ≫ g.hom := rfl

omit [GrpObj 𝒢] in
/-- `pullback.map` by identities, the third one up to equality.
See more: agkrrv-restricted-variation, §20.5.5, unnumbered.
See more: beilinson-drinfeld-hitchin, §5.2.1, §5.2.2(i).
Catalogue: rt-con-hecke-stack. -/
lemma pullback.map_id_of_eq {A B C : Over Z} {f : A ⟶ C} {g : B ⟶ C} (i₃ : C ⟶ C)
    (h : i₃ = 𝟙 C) (e₁ e₂) : pullback.map f g f g (𝟙 _) (𝟙 _) i₃ e₁ e₂ = 𝟙 _ := by
  subst h; exact pullback.map_id
omit [GrpObj 𝒢] in
/-- `pullback.map` of composites, the third one up to equality.
See more: agkrrv-restricted-variation, §20.5.5, unnumbered.
See more: beilinson-drinfeld-hitchin, §5.2.1, §5.2.2(i).
Catalogue: rt-con-hecke-stack. -/
lemma pullback.map_comp_of_eq {A B C A' B' C' A'' B'' C'' : Over Z} {f : A ⟶ C} {g : B ⟶ C}
    {f' : A' ⟶ C'} {g' : B' ⟶ C'} {f'' : A'' ⟶ C''} {g'' : B'' ⟶ C''} (i₁ : A ⟶ A')
    (j₁ : A' ⟶ A'') (i₂ : B ⟶ B') (j₂ : B' ⟶ B'') (i₃ : C ⟶ C') (j₃ : C' ⟶ C'') (k₃ : C ⟶ C'')
    (h : i₃ ≫ j₃ = k₃) (e₁ e₂ e₃ e₄ e₅ e₆) :
    pullback.map f g f' g' i₁ i₂ i₃ e₁ e₂ ≫ pullback.map f' g' f'' g'' j₁ j₂ j₃ e₃ e₄ =
      pullback.map f g f'' g'' (i₁ ≫ j₁) (i₂ ≫ j₂) k₃ e₅ e₆ := by
  subst h; exact pullback.map_comp _ _ _ _ _ _ _ _ _ _

/-- The action on `P|_U = P ×_Y U`: `g·(e, u) = (g e, u)`.
See more: agkrrv-restricted-variation, §20.5.5, unnumbered.
See more: beilinson-drinfeld-hitchin, §5.2.1, §5.2.2(i).
See more: frenkel-lectures-langlands-cft, §6.1, p. 64, prose.
See more: ginzburg-perverse-loop-group, §1.5, prose.
Catalogue: rt-con-hecke-stack. -/
instance Scheme.Torsor.restrictModObj {Y U : Over Z} (j : U ⟶ Y) (P : Scheme.Torsor 𝒢 Y) :
    ModObj 𝒢 (pullback P.proj j) where
  smul := pullback.lift ((𝒢 ◁ pullback.fst _ _) ≫ ModObj.smul (M := 𝒢) (X := P.tot))
    (snd _ _ ≫ pullback.snd _ _) (by
      simp only [Category.assoc, P.smul_proj, whiskerLeft_snd_assoc, pullback.condition])
  one_smul := by
    have h := ModObj.one_smul (M := 𝒢) P.tot
    simp only [MonoidalCategory.selfLeftAction_actionHomLeft,
      MonoidalCategory.selfLeftAction_actionUnitIso] at h ⊢
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, ← whisker_exchange_assoc, h, leftUnitor_naturality]
    · simp only [Category.assoc, pullback.lift_snd, whiskerRight_snd_assoc, leftUnitor_hom]
  mul_smul := by
    have h := ModObj.mul_smul (M := 𝒢) P.tot
    simp only [MonoidalCategory.selfLeftAction_actionHomLeft,
      MonoidalCategory.selfLeftAction_actionAssocIso,
      MonoidalCategory.selfLeftAction_actionHomRight] at h ⊢
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, ← whisker_exchange_assoc, h,
        associator_naturality_right_assoc]
      simp only [Category.assoc, pullback.lift_fst, ← whiskerLeft_comp_assoc]
    · simp only [MonoidalCategory.selfLeftAction_actionObj, Category.assoc, pullback.lift_snd,
        whiskerRight_snd_assoc, whiskerLeft_snd_assoc, associator_hom_snd_snd_assoc]

/-- The action on `P|_U`, followed by `P|_U → P`: `pr₁ (g · (e, u)) = g · e`.
See more: agkrrv-restricted-variation, §20.5.5, unnumbered.
See more: beilinson-drinfeld-hitchin, §5.2.1, §5.2.2(i).
Catalogue: rt-con-hecke-stack. -/
@[reassoc (attr := simp)] lemma Scheme.Torsor.restrictModObj_smul_fst {Y U : Over Z} (j : U ⟶ Y)
    (P : Scheme.Torsor 𝒢 Y) : ModObj.smul (M := 𝒢) (X := pullback P.proj j) ≫ pullback.fst _ _ =
      (𝒢 ◁ pullback.fst _ _) ≫ ModObj.smul (M := 𝒢) (X := P.tot) := pullback.lift_fst _ _ _
/-- The action on `P|_U`, followed by `P|_U → U`: `pr₂ (g · (e, u)) = u`.
See more: agkrrv-restricted-variation, §20.5.5, unnumbered.
See more: beilinson-drinfeld-hitchin, §5.2.1, §5.2.2(i).
Catalogue: rt-con-hecke-stack. -/
@[reassoc (attr := simp)] lemma Scheme.Torsor.restrictModObj_smul_snd {Y U : Over Z} (j : U ⟶ Y)
    (P : Scheme.Torsor 𝒢 Y) : ModObj.smul (M := 𝒢) (X := pullback P.proj j) ≫ pullback.snd _ _ =
      snd _ _ ≫ pullback.snd _ _ := pullback.lift_snd _ _ _

/-- Restriction along `j : U → Y`: `P ↦ P|_U = P ×_Y U` with `g·(e, u) = (g e, u)`.
See more: agkrrv-restricted-variation, §20.5.5, unnumbered.
See more: beilinson-drinfeld-hitchin, §5.2.1, §5.2.2(i).
See more: frenkel-lectures-langlands-cft, §6.1, p. 64, prose.
See more: ginzburg-perverse-loop-group, §1.5, prose.
Catalogue: rt-con-hecke-stack. -/
def Scheme.Torsor.restrict {Y U : Over Z} (j : U ⟶ Y) :
    Scheme.Torsor 𝒢 Y ⥤ Scheme.EquivariantOver 𝒢 U where
  obj P := { tot := pullback P.proj j, proj := pullback.snd _ _,
             smul_proj := pullback.lift_snd _ _ _ }
  map {P Q} φ :=
    { hom := pullback.map _ _ _ _ φ.hom (𝟙 _) (𝟙 _) (by rw [Category.comp_id, φ.hom_proj])
        (by rw [Category.comp_id, Category.id_comp])
      isModHom := ⟨by
        have h : ModObj.smul (M := 𝒢) (X := P.tot) ≫ φ.hom =
            (𝒢 ◁ φ.hom) ≫ ModObj.smul (M := 𝒢) (X := Q.tot) := IsModHom.smul_hom
        simp only [MonoidalCategory.selfLeftAction_actionHomRight]
        apply pullback.hom_ext
        · simp only [Category.assoc, restrictModObj_smul_fst_assoc, restrictModObj_smul_fst, h,
            ← whiskerLeft_comp_assoc, pullback.lift_fst]
        · simp only [Category.assoc, restrictModObj_smul_snd,
            whiskerLeft_snd_assoc, pullback.lift_snd, Category.comp_id]⟩
      hom_proj := pullback.lift_snd _ _ _ }
  map_id P := Scheme.EquivariantOver.Hom.ext (by
    simp only [Scheme.Torsor.id_hom, Scheme.EquivariantOver.id_hom, pullback.map_id])
  map_comp φ ψ := Scheme.EquivariantOver.Hom.ext (by
    simp only [Scheme.Torsor.comp_hom, Scheme.EquivariantOver.comp_hom, pullback.map_comp,
      Category.comp_id])

end Torsor

variable {X S : Scheme.{u}} {p : X ⟶ S} {𝒢 : Over X} [GrpObj 𝒢] {T : Over S}

/-- The graph `Γ_x : T → X_T = T ×_S X` of a `T`-point `x` of `X`: `Drinfeld.graph` (into
`X ×_S T`) followed by `pullbackSymmetry`, as `Bun`'s torsors live on `T ×_S X`.
See more: beilinson-drinfeld-hitchin, §5.2.1, §5.2.2(i).
Catalogue: rt-con-hecke-stack. -/
def pullbackGraph (x : T ⟶ Over.mk p) : T.left ⟶ ((Over.pullback p).obj T).left :=
  Drinfeld.graph p T x ≫ (pullbackSymmetry p T.hom).hom

namespace Bun

/-- `U = X_T ∖ Γ_x`, the complement of the closure of the graph (of the graph, `X → S` separated).
See more: beilinson-drinfeld-hitchin, §5.2.1, §5.2.2(i).
Catalogue: rt-con-hecke-stack. -/
def graphComplement (x : T ⟶ Over.mk p) : ((Over.pullback p).obj T).left.Opens :=
  ⟨(closure (Set.range (pullbackGraph x)))ᶜ, isClosed_closure.isOpen_compl⟩

/-- The inclusion `U ↪ X_T`, a map over `X`.
See more: beilinson-drinfeld-hitchin, §5.2.1, §5.2.2(i).
Catalogue: rt-con-hecke-stack. -/
def awayGraph (x : T ⟶ Over.mk p) :
    Over.mk ((graphComplement x).ι ≫ ((Over.pullback p).obj T).hom) ⟶ (Over.pullback p).obj T :=
  Over.homMk (graphComplement x).ι rfl

variable (p 𝒢) in
/-- `H^x_G(T)`, the fibre of the Hecke stack over a `T`-point `x`: `(P₁, P₂, α)` with `P_i`
`𝒢`-torsors on `X_T` and `α : P₁|_U ≅ P₂|_U` equivariant, `U = X_T ∖ Γ_x`; `h← = Comma.fst`,
`h→ = Comma.snd`. Morphisms: isomorphisms of `P₁`, `P₂` compatible with `α`.
See more: agkrrv-restricted-variation, §20.5.5, unnumbered.
See more: beilinson-drinfeld-hitchin, §5.2.1, §5.2.2(i).
See more: frenkel-lectures-langlands-cft, §6.1, p. 64, prose.
See more: ginzburg-perverse-loop-group, §1.5, prose.
Catalogue: rt-con-hecke-stack. -/
abbrev HeckeAt (T : Over S) (x : T ⟶ Over.mk p) :=
  Comma (Scheme.Torsor.restrict (𝒢 := 𝒢) (awayGraph x)).core
    (Scheme.Torsor.restrict (𝒢 := 𝒢) (awayGraph x)).core

variable (p 𝒢) in
/-- The Hecke stack `H_G`, for `X → S` separated: points `(T, x, P₁, P₂, α)` with `x ∈ X(T)` and
`(P₁, P₂, α) ∈ H^x_G(T)`. Separatedness makes `Γ_x` closed, so that `X ×_S f` carries
`X_{T'} ∖ Γ_{x f}` into `X_T ∖ Γ_x` and `α` pulls back.
See more: agkrrv-restricted-variation, §20.5.5, unnumbered.
See more: beilinson-drinfeld-hitchin, §5.2.1, §5.2.2(i).
See more: frenkel-lectures-langlands-cft, §6.1, p. 64, prose.
See more: ginzburg-perverse-loop-group, §1.5, prose.
Catalogue: rt-con-hecke-stack. -/
structure Hecke [IsSeparated p] where
  /-- The test scheme `T → S`. -/ base : Over S
  /-- The point `x ∈ X(T)`. -/ x : base ⟶ Over.mk p
  /-- The point `(P₁, P₂, α)` of `H^x_G(T)`. -/ pt : HeckeAt p 𝒢 base x

variable [IsSeparated p]

/-- A morphism `(T', x', P₁', P₂', α') → (T, x, P₁, P₂, α)` of `H_G`: `f : T' → T` with
`x' = x ∘ f`, morphisms `P_i' → P_i` of `Bun_𝒢` over `f`, and `α' = f^*α` on `U' → U`.
See more: agkrrv-restricted-variation, §20.5.5, unnumbered.
See more: beilinson-drinfeld-hitchin, §5.2.1, §5.2.2(i).
See more: frenkel-lectures-langlands-cft, §6.1, p. 64, prose.
See more: ginzburg-perverse-loop-group, §1.5, prose.
Catalogue: rt-con-hecke-stack. -/
@[ext]
structure Hecke.Hom (a b : Hecke p 𝒢) where
  /-- `f : T' → T`. -/ base : a.base ⟶ b.base
  x_comp : base ≫ b.x = a.x
  /-- `P₁' → P₁`. -/ left : a.pt.left.of.tot ⟶ b.pt.left.of.tot
  [isModHom_left : IsModHom 𝒢 left]
  isPullback_left : IsPullback left a.pt.left.of.proj b.pt.left.of.proj ((Over.pullback p).map base)
  /-- `P₂' → P₂`. -/ right : a.pt.right.of.tot ⟶ b.pt.right.of.tot
  [isModHom_right : IsModHom 𝒢 right]
  isPullback_right :
    IsPullback right a.pt.right.of.proj b.pt.right.of.proj ((Over.pullback p).map base)
  restricts : ∃ (g : _ ⟶ _) (hg : awayGraph a.x ≫ (Over.pullback p).map base =
      g ≫ awayGraph b.x),
    pullback.map a.pt.left.of.proj (awayGraph a.x) b.pt.left.of.proj (awayGraph b.x) left g _
        isPullback_left.w.symm hg ≫ b.pt.hom.iso.hom.hom =
      a.pt.hom.iso.hom.hom ≫ pullback.map a.pt.right.of.proj (awayGraph a.x) b.pt.right.of.proj
        (awayGraph b.x) right g _ isPullback_right.w.symm hg
attribute [instance] Hecke.Hom.isModHom_left Hecke.Hom.isModHom_right

/-- `H_G` as a category (over `Sch/S` through `base`).
See more: agkrrv-restricted-variation, §20.5.5, unnumbered.
See more: beilinson-drinfeld-hitchin, §5.2.1, §5.2.2(i).
See more: frenkel-lectures-langlands-cft, §6.1, p. 64, prose.
See more: ginzburg-perverse-loop-group, §1.5, prose.
Catalogue: rt-con-hecke-stack. -/
instance : Category (Hecke p 𝒢) where
  Hom := Hecke.Hom
  id a :=
    { base := 𝟙 _, x_comp := Category.id_comp _, left := 𝟙 _, right := 𝟙 _
      isPullback_left := by rw [CategoryTheory.Functor.map_id]; exact IsPullback.id_horiz _
      isPullback_right := by rw [CategoryTheory.Functor.map_id]; exact IsPullback.id_horiz _
      restricts := ⟨𝟙 _, by rw [CategoryTheory.Functor.map_id, Category.comp_id,
        Category.id_comp], by
        rw [pullback.map_id_of_eq _ (CategoryTheory.Functor.map_id _ _),
          pullback.map_id_of_eq _ (CategoryTheory.Functor.map_id _ _)]
        exact (Category.id_comp _).trans (Category.comp_id _).symm⟩ }
  comp {a b c} f g :=
    { base := f.base ≫ g.base
      x_comp := by rw [Category.assoc, g.x_comp, f.x_comp]
      left := f.left ≫ g.left, right := f.right ≫ g.right
      isPullback_left := by
        rw [CategoryTheory.Functor.map_comp]
        exact f.isPullback_left.paste_horiz g.isPullback_left
      isPullback_right := by
        rw [CategoryTheory.Functor.map_comp]
        exact f.isPullback_right.paste_horiz g.isPullback_right
      restricts := by
        obtain ⟨g₁, hg₁, e₁⟩ := f.restricts
        obtain ⟨g₂, hg₂, e₂⟩ := g.restricts
        refine ⟨g₁ ≫ g₂, by rw [CategoryTheory.Functor.map_comp, reassoc_of% hg₁, hg₂,
          Category.assoc], ?_⟩
        rw [← pullback.map_comp_of_eq _ _ _ _ _ _ _ (CategoryTheory.Functor.map_comp _ _ _).symm
            f.isPullback_left.w.symm hg₁ g.isPullback_left.w.symm hg₂,
          ← pullback.map_comp_of_eq _ _ _ _ _ _ _ (CategoryTheory.Functor.map_comp _ _ _).symm
            f.isPullback_right.w.symm hg₁ g.isPullback_right.w.symm hg₂]
        erw [Category.assoc, e₂, reassoc_of% e₁]
        exact Category.assoc _ _ _ }
  id_comp f := Hecke.Hom.ext (Category.id_comp _) (Category.id_comp _) (Category.id_comp _)
  comp_id f := Hecke.Hom.ext (Category.comp_id _) (Category.comp_id _) (Category.comp_id _)
  assoc f g h := Hecke.Hom.ext (Category.assoc _ _ _) (Category.assoc _ _ _) (Category.assoc _ _ _)

/-- `h← : H_G → Bun_G`, `(T, x, P₁, P₂, α) ↦ (T, P₁)`.
See more: agkrrv-restricted-variation, §20.5.5, unnumbered.
See more: beilinson-drinfeld-hitchin, §5.2.1, §5.2.2(i).
See more: frenkel-lectures-langlands-cft, §6.1, p. 64, prose.
See more: ginzburg-perverse-loop-group, §1.5, prose.
Catalogue: rt-con-hecke-stack. -/
def Hecke.hLeft : Hecke p 𝒢 ⥤ Bun p 𝒢 where
  obj a := ⟨a.base, a.pt.left.of⟩
  map f := { base := f.base, tot := f.left, isPullback := f.isPullback_left }

/-- `h→ : H_G → Bun_G`, `(T, x, P₁, P₂, α) ↦ (T, P₂)`.
See more: agkrrv-restricted-variation, §20.5.5, unnumbered.
See more: beilinson-drinfeld-hitchin, §5.2.1, §5.2.2(i).
See more: frenkel-lectures-langlands-cft, §6.1, p. 64, prose.
See more: ginzburg-perverse-loop-group, §1.5, prose.
Catalogue: rt-con-hecke-stack. -/
def Hecke.hRight : Hecke p 𝒢 ⥤ Bun p 𝒢 where
  obj a := ⟨a.base, a.pt.right.of⟩
  map f := { base := f.base, tot := f.right, isPullback := f.isPullback_right }

/-- `s : H_G → X`, `(T, x, P₁, P₂, α) ↦ x`, into `X` as the category `Sch/X` of its points (with
`h→` it is `(h→, s) : H_G → Bun_G × X`).
See more: agkrrv-restricted-variation, §20.5.5, unnumbered.
See more: beilinson-drinfeld-hitchin, §5.2.1, §5.2.2(i).
See more: frenkel-lectures-langlands-cft, §6.1, p. 64, prose.
See more: ginzburg-perverse-loop-group, §1.5, prose.
Catalogue: rt-con-hecke-stack. -/
def Hecke.supp : Hecke p 𝒢 ⥤ Over (Over.mk p) where
  obj a := Over.mk a.x
  map f := Over.homMk f.base f.x_comp

end Bun

namespace Laumon

variable {X S : Scheme.{u}} {p : X ⟶ S} {T : Over S} {Ω : X.Modules} {n : ℕ}

variable (p T Ω n) in
/-- `Bun'_n ×_{Bun_n} H^1_n`: `(M', s' : Ω^{n-1} → M')` in `Bun'_n`, `β : M' ↪ M` of length `1`,
and an isomorphism of the two `M'`; `''h→` is `Comma.fst`, `(M', s')`.
See more: fgv-whittaker-patterns, §7.2, unnumbered (diagram (7.1)).
Catalogue: rt-con-hecke-correspondence-pulled-back-bun-n. -/
abbrev HeckeBunPrime :=
  Comma (SectionedSheaves.forget (coh := IsLocallyFreeWithRank (Y := family p T) fun _ ↦ n)
    (ω := Ω)) (LowerModification.hLeft : LowerModification p T n 1 ⥤ BundlePoints p T n)

/-- See more: fgv-whittaker-patterns, §7.2, unnumbered (diagram (7.1)).
Catalogue: rt-con-hecke-correspondence-pulled-back-bun-n. -/
def HeckeBunPrime.hLeftPrime : HeckeBunPrime p T Ω n ⥤ StructuredArrow (family.const p T Ω)
    (ObjectProperty.ι (IsLocallyFreeWithRank (Y := family p T) fun _ ↦ n)) where
  obj z :=
    let e : z.left.of.obj.right.obj ⟶ z.right.sub := (CoreHom.iso z.hom).hom.hom
    let s : family.const p T Ω ⟶ z.right.sheaf := z.left.of.obj.hom ≫ e ≫ z.right.emb
    { left := ⟨⟨⟩⟩, right := ⟨z.right.sheaf, z.right.sheaf_rank⟩, hom := s }
  map {z w} φ := StructuredArrow.homMk
    (ObjectProperty.homMk (HeckeLaumon.Hom.sheaf φ.right).hom) (by
      have hl := StructuredArrow.w (CoreHom.iso φ.left).hom.hom
      have hc : (StructuredArrow.Hom.right (CoreHom.iso φ.left).hom.hom).hom ≫
          (CoreHom.iso w.hom).hom.hom =
          (CoreHom.iso z.hom).hom.hom ≫ (HeckeLaumon.Hom.sub φ.right).hom :=
        congrArg (fun f : SectionedSheaves.forget.obj z.left ⟶
          LowerModification.hLeft.obj w.right ↦ (CoreHom.iso f).hom.hom) φ.w
      have he := HeckeLaumon.Hom.emb_comm φ.right
      erw [Category.assoc, Category.assoc, he, ← reassoc_of% hc, Category.assoc, reassoc_of% hl]
      rfl)
  map_id _ := rfl
  map_comp _ _ := rfl

end Laumon

end AlgebraicGeometry
