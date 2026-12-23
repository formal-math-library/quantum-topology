import Canon.AlgebraicGeometry.Group.Torsor.Galois
import Canon.AlgebraicGeometry.Sites.EtaleCohomology
import Mathlib.Algebra.Category.Grp.FilteredColimits
import Mathlib.CategoryTheory.Limits.Types.ColimitType
import Mathlib.CategoryTheory.Sites.NonabelianCohomology.H1
import Mathlib.CategoryTheory.Sites.Plus

universe w' w v u

open CategoryTheory Limits Opposite MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace CategoryTheory

variable {C : Type u} [Category.{v} C]

namespace PresheafOfGroups

/-- A right action of `G` on `T`: right actions `T(U) × G(U) → T(U)`, functorial in `U`.
Original citation: Poonen, Rational Points on Varieties, Definition 6.5.7.
See more: Calmès–Fasel, Groupes classiques, arXiv:1401.1992, Définitions 2.2.2.1–2.2.2.2, Exemple
2.2.2.3, Proposition 2.2.2.4; Anschütz, Lecture notes on étale cohomology, Definition 4.38; Gille,
Introduction to reductive group schemes over rings.
Catalogue: nt-def-torsor-sheaf. -/
structure RightAction (G : Cᵒᵖ ⥤ GrpCat.{w}) (T : Cᵒᵖ ⥤ Type w) where
  /-- The action `(t, g) ↦ t g` on sections over `U`. -/
  act {U : Cᵒᵖ} : T.obj U → G.obj U → T.obj U
  act_one {U : Cᵒᵖ} (t : T.obj U) : act t 1 = t
  act_mul {U : Cᵒᵖ} (t : T.obj U) (g h : G.obj U) : act (act t g) h = act t (g * h)
  map_act {U V : Cᵒᵖ} (f : U ⟶ V) (t : T.obj U) (g : G.obj U) :
    T.map f (act t g) = act (T.map f t) (G.map f g)

variable {G : Cᵒᵖ ⥤ GrpCat.{w}}

variable (G) in
/-- The right action of `G` on itself by right translations, `(t, g) ↦ t g`.
Original citation: Poonen, Rational Points on Varieties, Definition 6.5.7.
See more: Calmès–Fasel, Groupes classiques, arXiv:1401.1992, Définitions 2.2.2.1–2.2.2.2, Exemple
2.2.2.3, Proposition 2.2.2.4; Anschütz, Lecture notes on étale cohomology, Definition 4.38; Gille,
Introduction to reductive group schemes over rings.
Catalogue: nt-def-torsor-sheaf. -/
def RightAction.regular : RightAction G (G ⋙ forget GrpCat) where
  act {U} t g := (show G.obj U from t) * g
  act_one {U} t := mul_one (show G.obj U from t)
  act_mul {U} t g h := mul_assoc (show G.obj U from t) g h
  map_act f t g := (G.map f).hom.map_mul t g

variable {T : Cᵒᵖ ⥤ Type w} (a : RightAction G T)

/-- A trivialization of `T` over `U`: an isomorphism `T|_U ≅ G|_U` on `C/U` carrying the
action on `T|_U` to the action of `G|_U` on itself by right translations.
Original citation: Poonen, Rational Points on Varieties, Definition 6.5.7.
See more: Calmès–Fasel, Groupes classiques, arXiv:1401.1992, Définitions 2.2.2.1–2.2.2.2, Exemple
2.2.2.3, Proposition 2.2.2.4; Anschütz, Lecture notes on étale cohomology, Definition 4.38; Gille,
Introduction to reductive group schemes over rings.
Catalogue: nt-def-torsor-sheaf. -/
structure RightAction.Trivialization (U : C) where
  /-- The isomorphism `T|_U ≅ G|_U`. -/
  iso : (Over.forget U).op ⋙ T ≅ (Over.forget U).op ⋙ G ⋙ forget GrpCat
  iso_act (V : (Over U)ᵒᵖ) (t : T.obj (op V.unop.left)) (g : G.obj (op V.unop.left)) :
    (show G.obj (op V.unop.left) from iso.hom.app V (a.act t g)) =
      (show G.obj (op V.unop.left) from iso.hom.app V t) * g

/-- A covering `{Yᵢ}` of the final object trivializes `T`: equivariant `T|_{Yᵢ} ≅ G|_{Yᵢ}`.
Original citation: Poonen, Rational Points on Varieties, Definition 6.5.8.
See more: Calmès–Fasel, Groupes classiques, arXiv:1401.1992, Définition 2.2.2.5, Proposition 2.2.2.4;
Anschütz, Lecture notes on étale cohomology, Definition 4.38; Vistoli, Notes on Grothendieck
topologies, arXiv:math/0412512, Proposition 4.43.
Catalogue: nt-def-trivializing-covering-for-a-torsor-sheaf. -/
def RightAction.IsTrivializingCovering (J : GrothendieckTopology C) {I : Type w'} (Y : I → C) :
    Prop :=
  J.CoversTop Y ∧ ∀ i, Nonempty (a.Trivialization (Y i))

variable (G) in
/-- `Ȟ⁰(𝒰, G) ⊆ ∏ᵢ G(Uᵢ)`: the `α` with `α_i|_T = α_j|_T` for all `T ⟶ Uᵢ`, `T ⟶ Uⱼ`.
Original citation: Poonen, Rational Points on Varieties, Remark 6.4.14.
See more: Bauer, Characteristic classes in topology, geometry, and algebra; Achinger, Fundamental
groups in algebraic geometry.
Catalogue: nt-def-nonabelian-h-1. -/
def H0 {I : Type w'} (U : I → C) : Subgroup (ZeroCochain G U) where
  carrier := {α | ∀ (i j : I) ⦃T : C⦄ (a : T ⟶ U i) (b : T ⟶ U j),
    G.map a.op (α i) = G.map b.op (α j)}
  mul_mem' hx hy i j T a b := by simp only [Cochain₀.mul_apply, map_mul, hx i j a b, hy i j a b]
  one_mem' i j T a b := by simp only [Cochain₀.one_apply, map_one]
  inv_mem' hx i j T a b := by simp only [Cochain₀.inv_apply, map_inv, hx i j a b]

/-- The pullback `(φ^*γ)_{ij} = γ_{φ(i)φ(j)}|` of a 1-cocycle along a refinement `φ : 𝒰 ⟶ 𝒱`.
Original citation: Poonen, Rational Points on Varieties, Remark 6.4.14.
See more: Bauer, Characteristic classes in topology, geometry, and algebra; Achinger, Fundamental
groups in algebraic geometry.
Catalogue: nt-def-nonabelian-h-1. -/
def OneCocycle.comap {X Y : FormalCoproduct.{w'} C} (φ : X ⟶ Y) (γ : OneCocycle G Y.obj) :
    OneCocycle G X.obj where
  ev i j _ a b := γ.ev (φ.f i) (φ.f j) (a ≫ φ.φ i) (b ≫ φ.φ j)
  ev_precomp i j T T' ψ a b := by rw [γ.ev_precomp]; simp only [Category.assoc]
  ev_trans i j k T a b c := γ.ev_trans _ _ _ _ _ _

variable (G) in
/-- `𝒰 ↦ Ȟ⁰(𝒰, G)` on families and refinement data, `α ↦ (α_{φ(i)}|_{Uᵢ})ᵢ`.
Original citation: Poonen, Rational Points on Varieties, Remark 6.4.14.
See more: Bauer, Characteristic classes in topology, geometry, and algebra; Achinger, Fundamental
groups in algebraic geometry.
Catalogue: nt-def-nonabelian-h-1. -/
def H0Functor : (FormalCoproduct.{w'} C)ᵒᵖ ⥤ Type (max w w') where
  obj X := H0 G X.unop.obj
  map φ := TypeCat.ofHom fun α => ⟨fun i => G.map (φ.unop.φ i).op (α.1 (φ.unop.f i)),
    fun i j T a b => by
      simpa only [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp] using
        α.2 _ _ (a ≫ φ.unop.φ i) (b ≫ φ.unop.φ j)⟩
  map_id X := by
    ext α; funext i; change G.map (𝟙 _).op (α.1 i) = α.1 i
    simp only [op_id, Functor.map_id, GrpCat.hom_id, MonoidHom.id_apply]
  map_comp φ ψ := by
    ext α; funext i
    change G.map (ψ.unop.φ i ≫ φ.unop.φ _).op (α.1 _) =
      G.map (ψ.unop.φ i).op (G.map (φ.unop.φ _).op (α.1 _))
    rw [op_comp, Functor.map_comp]; rfl

variable (G) in
/-- `𝒰 ↦ Ȟ¹(𝒰, G)` (Mathlib's `H1`) on families and refinement data, `[γ] ↦ [φ^*γ]`.
Original citation: Poonen, Rational Points on Varieties, Remark 6.4.14.
See more: Bauer, Characteristic classes in topology, geometry, and algebra; Achinger, Fundamental
groups in algebraic geometry.
Catalogue: nt-def-nonabelian-h-1. -/
def H1Functor : (FormalCoproduct.{w'} C)ᵒᵖ ⥤ Type (max u v w w') where
  obj X := H1 G X.unop.obj
  map φ := TypeCat.ofHom <| Quot.map (OneCocycle.comap φ.unop) fun γ₁ γ₂ ⟨α, h⟩ =>
    ⟨fun i => G.map (φ.unop.φ i).op (α (φ.unop.f i)), fun i j T a b => by
      simpa only [OneCocycle.comap, ← ConcreteCategory.comp_apply, ← Functor.map_comp,
        ← op_comp] using h _ _ (a ≫ φ.unop.φ i) (b ≫ φ.unop.φ j)⟩
  map_id X := by
    ext ⟨γ⟩; refine congrArg (Quot.mk _) ?_; obtain ⟨⟨ev, _⟩, _⟩ := γ
    have key : ∀ {Z : FormalCoproduct.{w'} C} (γ₁ γ₂ : OneCocycle G Z.obj), γ₁.ev = γ₂.ev →
        γ₁ = γ₂ := by
      rintro Z ⟨⟨_, _⟩, _⟩ ⟨⟨_, _⟩, _⟩ h; cases h; rfl
    apply key; funext i j T a b
    change ev i j (a ≫ 𝟙 _) (b ≫ 𝟙 _) = ev i j a b
    rw [Category.comp_id, Category.comp_id]
  map_comp φ ψ := by
    ext ⟨γ⟩; refine congrArg (Quot.mk _) ?_; obtain ⟨⟨ev, _⟩, _⟩ := γ
    have key : ∀ {Z : FormalCoproduct.{w'} C} (γ₁ γ₂ : OneCocycle G Z.obj), γ₁.ev = γ₂.ev →
        γ₁ = γ₂ := by
      rintro Z ⟨⟨_, _⟩, _⟩ ⟨⟨_, _⟩, _⟩ h; cases h; rfl
    apply key; funext i j T a b
    change ev _ _ (a ≫ ψ.unop.φ i ≫ φ.unop.φ _) (b ≫ ψ.unop.φ j ≫ φ.unop.φ _) =
      ev _ _ ((a ≫ ψ.unop.φ i) ≫ φ.unop.φ _) ((b ≫ ψ.unop.φ j) ≫ φ.unop.φ _)
    rw [Category.assoc, Category.assoc]

end PresheafOfGroups

/-- A `G`-torsor sheaf: a sheaf of sets `T` with a right action of the group sheaf `G` such that
the `U` with an equivariant `T|_U ≅ G|_U` cover the final object `S` (some `{Uᵢ → S}` does).
Original citation: Poonen, Rational Points on Varieties, Definition 6.5.7.
See more: Calmès–Fasel, Groupes classiques, arXiv:1401.1992, Définitions 2.2.2.1–2.2.2.2, Exemple
2.2.2.3, Proposition 2.2.2.4; Anschütz, Lecture notes on étale cohomology, Definition 4.38; Gille,
Introduction to reductive group schemes over rings.
Catalogue: nt-def-torsor-sheaf. -/
structure Sheaf.RightTorsor {J : GrothendieckTopology C} (G : Sheaf J GrpCat.{w}) where
  /-- The underlying sheaf of sets `T`. -/
  obj : Sheaf J (Type w)
  /-- The right action of `G` on `T`. -/
  act : PresheafOfGroups.RightAction G.obj obj.obj
  coversTop : J.CoversTop fun U : {U : C // Nonempty (act.Trivialization U)} => U.1

variable (J : GrothendieckTopology C) (G : Cᵒᵖ ⥤ GrpCat.{w})

/-- The covering families `𝒰 = {Uᵢ}` of the final object, with refinement data.
Original citation: Poonen, Rational Points on Varieties, Remark 6.4.14.
See more: Bauer, Characteristic classes in topology, geometry, and algebra; Achinger, Fundamental
groups in algebraic geometry.
Catalogue: nt-def-nonabelian-h-1. -/
abbrev GrothendieckTopology.CoveringFamily : Type (max u (w' + 1)) :=
  ObjectProperty.FullSubcategory fun X : FormalCoproduct.{w'} C => J.CoversTop X.obj

/-- The diagram `𝒰 ↦ Ȟ⁰(𝒰, G)` on covering families and refinement data.
Original citation: Poonen, Rational Points on Varieties, Remark 6.4.14.
See more: Bauer, Characteristic classes in topology, geometry, and algebra; Achinger, Fundamental
groups in algebraic geometry.
Catalogue: nt-def-nonabelian-h-1. -/
def GrothendieckTopology.cechH0Diagram : (J.CoveringFamily.{w'})ᵒᵖ ⥤ Type (max w w') :=
  (ObjectProperty.ι _).op ⋙ PresheafOfGroups.H0Functor G

/-- The diagram `𝒰 ↦ Ȟ¹(𝒰, G)` on covering families and refinement data.
Original citation: Poonen, Rational Points on Varieties, Remark 6.4.14.
See more: Bauer, Characteristic classes in topology, geometry, and algebra; Achinger, Fundamental
groups in algebraic geometry.
Catalogue: nt-def-nonabelian-h-1. -/
def GrothendieckTopology.cechH1Diagram : (J.CoveringFamily.{w'})ᵒᵖ ⥤ Type (max u v w w') :=
  (ObjectProperty.ι _).op ⋙ PresheafOfGroups.H1Functor G

/-- The Čech `Ȟ⁰(G) = colim_R Ȟ⁰(R, G)`, a group, for `G` possibly nonabelian: the filtered
colimit over covering sieves `R` of the final object of the compatible families on `R`. This is
`J.diagram`, whose colimit is Mathlib's plus construction `J.plusObj` (Stacks 00W1), with `G`
lifted to `GrpCat.{max u v w}` so that the colimit exists.
Original citation: Poonen, Rational Points on Varieties, Remark 6.4.14.
See more: Bauer, Characteristic classes in topology, geometry, and algebra; Achinger, Fundamental
groups in algebraic geometry.
Catalogue: nt-def-nonabelian-h-1. -/
def GrothendieckTopology.cechH0 [HasTerminal C] : GrpCat.{max u v w} :=
  GrpCat.FilteredColimits.colimit.{max u v, w}
    (J.diagram (G ⋙ GrpCat.uliftFunctor.{max u v}) (⊤_ C))

/-- The Čech `Ȟ¹(G) = colim_𝒰 Ȟ¹(𝒰, G)`, a pointed set, for `G` possibly nonabelian.
Original citation: Poonen, Rational Points on Varieties, Remark 6.4.14.
See more: Bauer, Characteristic classes in topology, geometry, and algebra; Achinger, Fundamental
groups in algebraic geometry.
Catalogue: nt-def-nonabelian-h-1. -/
def GrothendieckTopology.cechH1 : Type (max u v w (w' + 1)) :=
  (J.cechH1Diagram.{w'} G).ColimitType

/-- The one-member covering `{S}` of the final object `S`.
Original citation: Poonen, Rational Points on Varieties, Remark 6.4.14.
See more: Bauer, Characteristic classes in topology, geometry, and algebra; Achinger, Fundamental
groups in algebraic geometry.
Catalogue: nt-def-nonabelian-h-1. -/
def GrothendieckTopology.terminalCoveringFamily [HasTerminal C] : J.CoveringFamily.{w'} :=
  ⟨⟨PUnit, fun _ => ⊤_ C⟩, fun X => GrothendieckTopology.superset_covering _
    (fun Y _ _ => ⟨PUnit.unit, ⟨terminal.from Y⟩⟩) (GrothendieckTopology.top_mem _ X)⟩

/-- The distinguished point of `Ȟ¹(G)`: the class of the trivial cocycle `g_{ij} = 1`.
Original citation: Poonen, Rational Points on Varieties, Remark 6.4.14.
See more: Bauer, Characteristic classes in topology, geometry, and algebra; Achinger, Fundamental
groups in algebraic geometry.
Catalogue: nt-def-nonabelian-h-1. -/
instance [HasTerminal C] : One (J.cechH1.{w'} G) :=
  ⟨(J.cechH1Diagram G).ιColimitType (op J.terminalCoveringFamily)
    (PresheafOfGroups.OneCocycle.class 1)⟩

variable {D : Type*} [Category D] [CartesianMonoidalCategory D]

/-- The functor of points `U ↦ P(U)` of a right `G`-object `P`, `(t, g) ↦ (t, g) ≫ act`; for
`D = Sch/S` it compares scheme torsors with torsor sheaves.
Original citation: Poonen, Rational Points on Varieties, Definition 6.5.7.
See more: Gille, Introduction to reductive group schemes over rings; Calmès–Fasel, Groupes classiques,
arXiv:1401.1992, Définitions 2.2.2.1–2.2.2.2, Exemple 2.2.2.3, Proposition 2.2.2.4; Anschütz,
Lecture notes on étale cohomology, Definition 4.38.
Catalogue: nt-def-torsor-sheaf. -/
def yonedaRightAction (G P : D) [GrpObj G] [RightActObj G P] :
    PresheafOfGroups.RightAction (yonedaGrpObj G) (yoneda.obj P) where
  act {U} t g := lift (t : U.unop ⟶ P) (g : U.unop ⟶ G) ≫ RightActObj.act
  act_one t := RightActObj.act_one t
  act_mul t g h := (RightActObj.act_mul t g h).symm
  map_act f t g := by
    exact comp_lift_assoc f.unop t g _

end CategoryTheory

namespace AlgebraicGeometry.Scheme

/-- `H¹(S, G) := Ȟ¹_fppf(S, G)`, `Ȟ¹` of the functor of points of `G` on the big fppf site.
Original citation: Poonen, Rational Points on Varieties, §6.5.5.
See more: Margaux, Passage to the limit in non-abelian Čech cohomology, §2, first paragraph; Conrad,
Reductive group schemes; Conrad, Finiteness theorems for algebraic groups over function fields,
Remark 1.2.1.
Catalogue: nt-not-abbreviated-notation-h-1-s-g-for-fppf-ech-cohomology. -/
abbrev fppfH1 (S : Scheme.{u}) (G : Over S) [GrpObj G] : Type (u + 1) :=
  (fppfTopology.over S).cechH1.{u} (yonedaGrpObj G)

end AlgebraicGeometry.Scheme
