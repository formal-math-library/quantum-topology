import Canon.AlgebraicGeometry.FormalGroup.Coordinate
import Mathlib.CategoryTheory.Bicategory.Functor.Cat.ObjectProperty
import Mathlib.CategoryTheory.Sites.SheafHom

universe u

open CategoryTheory Limits Opposite Pseudofunctor

namespace AlgebraicGeometry

open Scheme

set_option hygiene false in
local notation "𝓜fgl" => CoGrothendieck _root_.FormalGroup.moduliPrestack.{u}

/-- The morphisms `(f, φ)` of `∫ᶜ` (fpqc sheaves of abelian groups over schemes) with `φ : H → f^*G`
invertible.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, Definition 2.5.
See more: Behrens, Topological modular and automorphic forms, Remark 1.2.16.
See more: Lurie, A survey of elliptic cohomology, §1.2, unnumbered.
Catalogue: ht-def-moduli-stack-of-formal-groups-2. -/
def FormalGroupModuli.fiberIsIso : MorphismProperty
    (CoGrothendieck (Scheme.fpqcTopology.{u}.pseudofunctorOver AddCommGrpCat.{u})) :=
  fun _ _ f => IsIso f.fiber

/-- `fiberIsIso` is multiplicative: the fibre `φ ≫ f^*ψ ≫ (mapComp)⁻¹` of a composite is invertible.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, Definition 2.5.
See more: Behrens, Topological modular and automorphic forms, Remark 1.2.16.
See more: Lurie, A survey of elliptic cohomology, §1.2, unnumbered.
Catalogue: ht-def-moduli-stack-of-formal-groups-2. -/
instance FormalGroupModuli.fiberIsIso.isMultiplicative :
    FormalGroupModuli.fiberIsIso.{u}.IsMultiplicative where
  id_mem _ := by
    dsimp only [FormalGroupModuli.fiberIsIso, CoGrothendieck.categoryStruct_id_fiber]
    exact Iso.isIso_inv ((Cat.Hom.toNatIso
      ((Scheme.fpqcTopology.pseudofunctorOver AddCommGrpCat.{u}).mapId _)).app _)
  comp_mem {_ _ Z} f g hf hg :=
    have h₁ : IsIso f.fiber := hf; have h₂ : IsIso g.fiber := hg
    have h₃ : IsIso (((Scheme.fpqcTopology.pseudofunctorOver AddCommGrpCat.{u}).map
        f.base.op.toLoc).toFunctor.map g.fiber) := Functor.map_isIso _ _
    have h₄ : IsIso (((Scheme.fpqcTopology.pseudofunctorOver AddCommGrpCat.{u}).mapComp
        g.base.op.toLoc f.base.op.toLoc).inv.toNatTrans.app Z.fiber) := Iso.isIso_inv
      ((Cat.Hom.toNatIso ((Scheme.fpqcTopology.pseudofunctorOver AddCommGrpCat.{u}).mapComp
        g.base.op.toLoc f.base.op.toLoc)).app Z.fiber)
    IsIso.comp_isIso' h₁ (IsIso.comp_isIso' h₃ h₄)

/-- The moduli stack `M_fg` of (commutative, one-dimensional) formal groups: objects are pairs
`(S, G)` of a scheme and a formal group over it; a morphism `(T, H) → (S, G)` is `f : T → S` with
an isomorphism `φ : H ≅ f^*G` of fpqc sheaves of abelian groups over `T`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, Definition 2.5.
See more: Behrens, Topological modular and automorphic forms, Remark 1.2.16.
See more: Lurie, A survey of elliptic cohomology, §1.2, unnumbered.
Catalogue: ht-def-moduli-stack-of-formal-groups-2. -/
abbrev FormalGroupModuli : Type (u + 1) :=
  InducedCategory (WideSubcategory FormalGroupModuli.fiberIsIso.{u})
    fun X : Σ S : Scheme.{u}, S.FormalGroup => ⟨⟨X.1, X.2.sheaf⟩⟩

/-- The structure functor `M_fg → Sch`, `(S, G) ↦ S`, exhibiting `M_fg` as fibred over schemes.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, Definition 2.5.
See more: Behrens, Topological modular and automorphic forms, Remark 1.2.16.
See more: Lurie, A survey of elliptic cohomology, §1.2, unnumbered.
Catalogue: ht-def-moduli-stack-of-formal-groups-2. -/
def FormalGroupModuli.toScheme : FormalGroupModuli.{u} ⥤ Scheme.{u} :=
  inducedFunctor _ ⋙ wideSubcategoryInclusion _ ⋙ CoGrothendieck.forget _

/-- The fpqc sheaves of abelian groups `G` over `U` (for `U` over `Y`) all of whose base changes
`g^*G`, `g : V → U`, are isomorphic to (the sheaves of) formal groups over `V`: the objects of
`M_fg(U)`, stable under pullback.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, Definition 2.5.
See more: Behrens, Topological modular and automorphic forms, Remark 1.2.16.
See more: Lurie, A survey of elliptic cohomology, §1.2, unnumbered.
Catalogue: ht-def-moduli-stack-of-formal-groups-2. -/
def FormalGroupModuli.isFormalGroupSheaf (Y : Scheme.{u}) : Pseudofunctor.ObjectProperty
    ((Over.forget Y).op.toPseudofunctor.comp
      (Scheme.fpqcTopology.{u}.pseudofunctorOver AddCommGrpCat.{u})) where
  prop U G := ∀ ⦃V : Scheme.{u}⦄ (g : V ⟶ U.as.unop.left), ∃ H : V.FormalGroup,
    Nonempty (H.sheaf ≅ (Scheme.fpqcTopology.overMapPullback AddCommGrpCat.{u} g).obj G)

/-- `isFormalGroupSheaf` is stable under the pullbacks `f^*`: `g^*f^*G ≅ (f ∘ g)^*G`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, Definition 2.5.
See more: Behrens, Topological modular and automorphic forms, Remark 1.2.16.
See more: Lurie, A survey of elliptic cohomology, §1.2, unnumbered.
Catalogue: ht-def-moduli-stack-of-formal-groups-2. -/
instance FormalGroupModuli.isFormalGroupSheaf.isClosedUnderMapObj (Y : Scheme.{u}) :
    (FormalGroupModuli.isFormalGroupSheaf Y).IsClosedUnderMapObj where
  map_obj {_ _} G hG f V g := by
    obtain ⟨H, ⟨e⟩⟩ := hG (g ≫ f.as.unop.left)
    exact ⟨H, ⟨e ≪≫ ((Scheme.fpqcTopology.overMapPullbackComp AddCommGrpCat.{u} g
      f.as.unop.left).app G).symm⟩⟩

/-- `M_fg` over `Y` as a pseudofunctor `(Sch/Y)ᵒᵖ → Cat` (take `Y = Spec ℤ` for all schemes): the
sub-pseudofunctor of `U ↦ Sh_fpqc(Sch/U, Ab)` on formal groups (`isFormalGroupSheaf`) and their
isomorphisms (the core), with transition functors `f^*`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, Definition 2.5.
See more: Behrens, Topological modular and automorphic forms, Remark 1.2.16.
See more: Lurie, A survey of elliptic cohomology, §1.2, unnumbered.
Catalogue: ht-def-moduli-stack-of-formal-groups-2. -/
def FormalGroupModuli.pseudofunctor (Y : Scheme.{u}) :
    Pseudofunctor (LocallyDiscrete (Over Y)ᵒᵖ) Cat :=
  LocallyDiscrete.mkPseudofunctor
    (fun U => Cat.of (Core ((isFormalGroupSheaf Y).Obj (.mk U))))
    (fun f => ((isFormalGroupSheaf Y).map f.toLoc).core.toCatHom)
    (fun U => Cat.Hom.isoMk (((isFormalGroupSheaf Y).mapId (.mk U)).core ≪≫ Functor.coreId _))
    (fun f g => Cat.Hom.isoMk (((isFormalGroupSheaf Y).mapComp f.toLoc g.toLoc).core ≪≫
      Functor.coreComp _ _))
    (fun f g h => by
      have key : ∀ {C : Type _} [Category C] {a b : Core C} (e : a = b),
          (eqToHom e).iso.hom = eqToHom (congrArg Core.of e) := fun e => by subst e; rfl
      ext X
      apply Core.hom_ext
      refine (congrArg (fun η => η.toNatTrans.app X.of)
        ((isFormalGroupSheaf Y).fullsubcategory.map₂_associator f.toLoc g.toLoc
          h.toLoc)).symm.trans ?_
      rw [show (Bicategory.associator f.toLoc g.toLoc h.toLoc).hom =
          eqToHom (by simp only [Category.assoc]) from
        Subsingleton.elim _ _, PrelaxFunctor.map₂_eqToHom, Cat.eqToHom_app]
      exact (Cat.eqToHom_app _ _ _ _).trans (key _).symm)
    (fun f => by
      have key : ∀ {C : Type _} [Category C] {a b : Core C} (e : a = b),
          (eqToHom e).iso.hom = eqToHom (congrArg Core.of e) := fun e => by subst e; rfl
      ext X
      apply Core.hom_ext
      refine (congrArg (fun η => η.toNatTrans.app X.of)
        ((isFormalGroupSheaf Y).fullsubcategory.map₂_left_unitor f.toLoc)).symm.trans ?_
      rw [show (Bicategory.leftUnitor f.toLoc).hom =
          eqToHom (by simp only [Category.id_comp]) from
        Subsingleton.elim _ _, PrelaxFunctor.map₂_eqToHom, Cat.eqToHom_app]
      exact (Cat.eqToHom_app _ _ _ _).trans (key _).symm)
    (fun f => by
      have key : ∀ {C : Type _} [Category C] {a b : Core C} (e : a = b),
          (eqToHom e).iso.hom = eqToHom (congrArg Core.of e) := fun e => by subst e; rfl
      ext X
      apply Core.hom_ext
      refine (congrArg (fun η => η.toNatTrans.app X.of)
        ((isFormalGroupSheaf Y).fullsubcategory.map₂_right_unitor f.toLoc)).symm.trans ?_
      rw [show (Bicategory.rightUnitor f.toLoc).hom =
          eqToHom (by simp only [Category.comp_id]) from
        Subsingleton.elim _ _, PrelaxFunctor.map₂_eqToHom, Cat.eqToHom_app]
      exact (Cat.eqToHom_app _ _ _ _).trans (key _).symm)

/-- `Iso_S(G₁, G₂)`: to an affine `f : U → S` it assigns the isomorphisms `f^*G₁ ≅ f^*G₂`, as pairs
of mutually inverse maps between the restrictions of `G₁`, `G₂` to schemes over `U`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, §2.2, prose,
unnumbered (before Lemma 2.12).
Catalogue: ht-def-isomorphism-presheaf-of-formal-groups. -/
def Scheme.FormalGroup.isoPresheaf {S : Scheme.{u}} (G₁ G₂ : S.FormalGroup) :
    (ObjectProperty.FullSubcategory fun U : Over S => IsAffine U.left)ᵒᵖ ⥤ Type (u + 1) :=
  (CategoryTheory.ObjectProperty.ι _).op ⋙ Subfunctor.toFunctor (Subfunctor.mk
    (F := FunctorToTypes.prod (presheafHom G₁.sheaf.obj G₂.sheaf.obj)
      (presheafHom G₂.sheaf.obj G₁.sheaf.obj))
    (fun _ => {p | p.1 ≫ p.2 = 𝟙 _ ∧ p.2 ≫ p.1 = 𝟙 _})
    (fun i _ (hp : _ ∧ _) => show _ ∧ _ from
      ⟨congrArg (Functor.whiskerLeft (Over.map i.unop).op) hp.1,
        congrArg (Functor.whiskerLeft (Over.map i.unop).op) hp.2⟩))

namespace FormalGroupModuli
variable {X Y : FormalGroupModuli.{u}} (m : X ⟶ Y)

/-- The fibre `φ : H → g^*G` of a morphism `(g, φ) : (T, H) → (S, G)` carries `Ĥ` into `Ĝ`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, Remark 2.15, part 4.
Catalogue: ht-con-induced-coordinate-along-a-2-commuting-diagram-of-formal-gro. -/
def MapsFormalCompletion : Prop :=
  ∀ (V : (Over X.1)ᵒᵖ) (p : (⨆ n, X.2.nbhd n).toFunctor.obj V),
    m.hom.hom.fiber.hom.app V p.1 ∈
      (⨆ n, Y.2.nbhd n).obj (op ((Over.map m.hom.hom.base).obj V.unop))

/-- The function `(p, v) ↦ x(φ p, v)` on `Ĥ ×_T U` induced along `(g, φ) : (T, H) → (S, G)` by `x`
on `Ĝ ×_S g_! U`: the image of `x` under `H⁰(S, q_*O_Ĝ) → H⁰(T, g^*q_*O_Ĝ) ≅_{φ^*} H⁰(T, q_*O_Ĥ)`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, Remark 2.15, part 4.
Catalogue: ht-con-induced-coordinate-along-a-2-commuting-diagram-of-formal-gro. -/
def inducedFunction (hm : MapsFormalCompletion m) {U : Over X.1}
    (x : Y.2.FunctionOver ((Over.map m.hom.hom.base).obj U)) : X.2.FunctionOver U where
  app V := TypeCat.ofHom fun q => x.app (op ((Over.map m.hom.hom.base).obj V.unop))
    ((⟨m.hom.hom.fiber.hom.app V q.1.1, hm V q.1⟩, (Over.map m.hom.hom.base).map q.2) :
      (⨆ n, Y.2.nbhd n).toFunctor.obj (op ((Over.map m.hom.hom.base).obj V.unop)) ×
        ((Over.map m.hom.hom.base).obj V.unop ⟶ (Over.map m.hom.hom.base).obj U))
  naturality V W f := ConcreteCategory.hom_ext _ _ fun q => by
    have h₁ := ConcreteCategory.congr_hom (m.hom.hom.fiber.hom.naturality f) q.1.1
    have h₂ := ConcreteCategory.congr_hom
      (x.naturality ((Over.map m.hom.hom.base).map f.unop).op)
      ((⟨m.hom.hom.fiber.hom.app V q.1.1, hm V q.1⟩, (Over.map m.hom.hom.base).map q.2) :
        (⨆ n, Y.2.nbhd n).toFunctor.obj (op ((Over.map m.hom.hom.base).obj V.unop)) ×
          ((Over.map m.hom.hom.base).obj V.unop ⟶ (Over.map m.hom.hom.base).obj U))
    refine Eq.trans ?_ h₂
    exact congrArg (fun z => x.app (op ((Over.map m.hom.hom.base).obj W.unop)) z)
      (Prod.ext (Subtype.ext h₁) ((Over.map m.hom.hom.base).map_comp _ _))

end FormalGroupModuli

/-- The morphism of prestacks `M_fgl → M_fg`, `F ↦ G_F`: for each formal group law `F` over
an affine `X` a formal group `G_F` over `X` with a coordinate `x_F` in which its group law is `F`
(`x(a + b) = F(x a, x b)`), and for each `(f, α) : (X, F) → (Y, F')` of `M_fgl` a morphism
`(X, G_F) → (Y, G_{F'})` over `f`, functorially, under which `x_{F'}` induces `α(x_F)`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, §2.2, prose,
unnumbered (between Lemma 2.10 and Lemma 2.11).
Catalogue: ht-con-the-morphism-mfgl-to-mfg-sending-a-formal-group-law-to-its-a. -/
structure FormalGroupModuli.OfFGL where
  /-- The formal group `G_F` over `X`. -/
  formalGroup (P : 𝓜fgl) : P.base.obj.FormalGroup
  /-- The coordinate `x_F` of `G_F`. -/
  coord (P : 𝓜fgl) : (formalGroup P).FunctionOver (Over.mk (𝟙 P.base.obj))
  isCoordinate (P : 𝓜fgl) : (formalGroup P).IsCoordinate (coord P)
  coord_add (P : 𝓜fgl) (T : (Over P.base.obj)ᵒᵖ)
    (a b c : (⨆ n, (formalGroup P).nbhd n).toFunctor.obj T) (v : T.unop ⟶ Over.mk (𝟙 _))
    (N : ℕ) : c.1 = a.1 + b.1 → (coord P).app T (a, v) ^ (N + 1) = 0 →
      (coord P).app T (b, v) ^ (N + 1) = 0 → (coord P).app T (c, v) =
        ∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1),
        v.left.appTop (MvPowerSeries.coeff (Finsupp.single 0 i + Finsupp.single 1 j)
          P.fiber.toFormalGroup.toPowerSeries) * (coord P).app T (a, v) ^ i *
            (coord P).app T (b, v) ^ j
  /-- The morphism `(X, G_F) → (Y, G_{F'})` of `M_fg` of a morphism `(X, F) → (Y, F')`. -/
  map {P Q : 𝓜fgl} (m : P ⟶ Q) :
    Quiver.Hom (V := FormalGroupModuli.{u}) ⟨P.base.obj, formalGroup P⟩ ⟨Q.base.obj, formalGroup Q⟩
  map_base {P Q : 𝓜fgl} (m : P ⟶ Q) :
    (map m).hom.hom.base = AffineScheme.forgetToScheme.map m.base
  map_id (P : 𝓜fgl) : map (𝟙 P) = 𝟙 _
  map_comp {P Q R : 𝓜fgl} (m : P ⟶ Q) (n : Q ⟶ R) : map (m ≫ n) = map m ≫ map n
  map_coord {P Q : 𝓜fgl} (m : P ⟶ Q)
    (hm : FormalGroupModuli.MapsFormalCompletion (map m)) :
    (formalGroup P).IsCoordinateChange (coord P)
      (FormalGroupModuli.inducedFunction (map m) hm ((formalGroup Q).restrictFunction (coord Q)
        (Over.homMk (U := (Over.map (map m).hom.hom.base).obj (Over.mk (𝟙 _)))
          (V := Over.mk (𝟙 _)) (map m).hom.hom.base))) m.fiber.hom

/-- The functor `M_fgl → M_fg` of a realisation `F ↦ G_F`, lying over `Aff → Sch`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, §2.2, prose,
unnumbered (between Lemma 2.10 and Lemma 2.11).
Catalogue: ht-con-the-morphism-mfgl-to-mfg-sending-a-formal-group-law-to-its-a. -/
def FormalGroupModuli.OfFGL.functor (R : FormalGroupModuli.OfFGL.{u}) :
    𝓜fgl ⥤ FormalGroupModuli.{u} where
  obj P := ⟨P.base.obj, R.formalGroup P⟩
  map m := R.map m
  map_id := R.map_id
  map_comp := R.map_comp

/-- An object `(q : G → S, x)` of `M_coord`: a formal group `G` over `S` with a coordinate `x`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, Definition 2.17.
Catalogue: ht-def-moduli-stack-of-coordinatized-formal-groups. -/
structure CoordinatizedFormalGroupOverScheme where
  /-- The base scheme `S`. -/
  base : Scheme.{u}
  /-- The formal group `G` over `S`. -/
  formalGroup : base.FormalGroup
  /-- The coordinate `x`. -/
  coord : formalGroup.FunctionOver (Over.mk (𝟙 base))
  isCoordinate : formalGroup.IsCoordinate coord

/-- `M_coord`: coordinatized formal groups `(G/S, x)`; a morphism `(G/S, x) → (G'/S', x')` is
`f : S → S'` with an isomorphism `G ≅ f^*G'`, the coordinates not being required to correspond.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, Definition 2.17.
Catalogue: ht-def-moduli-stack-of-coordinatized-formal-groups. -/
abbrev CoordinatizedFormalGroupModuli : Type (u + 1) :=
  InducedCategory FormalGroupModuli.{u}
    fun X : CoordinatizedFormalGroupOverScheme.{u} => ⟨X.base, X.formalGroup⟩

end AlgebraicGeometry
