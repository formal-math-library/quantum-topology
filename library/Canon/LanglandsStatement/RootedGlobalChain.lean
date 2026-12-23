import Canon.LanglandsStatement.GlobalCut
import Canon.LanglandsStatement.SquareRootGerbe

/-!
# Chains of bundles on the curve with square roots of a line

A node of a chain without punctured labels is a cut: its bundle lives on the whole curve and is a
point of the stack of bundles. For a line `L` on that stack a chain with roots has at every cut a
square root of `L` at its bundle. Over the identity of the module without labels these are the
points of the gerbe of square roots of `L`; over one acting Hecke colour they are the points of
the Hecke stack with roots at the bundles before and after the modification.

## Main definitions

* `LanglandsStatement.RootedGlobalChain L`: the category of chains with roots of `L` at the cuts.
* `LanglandsStatement.RootedGlobalChain.toChain`, `toOperation`, `toAlgebra`: the projections.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory ClassicalLanglands

namespace LanglandsStatement

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {G : Over (Spec (CommRingCat.of k))} [GrpObj G]

variable (L : StackLine (bunStack X G))

/-- A chain of modifications of bundles on the curve with a square root of `L` at the bundle of
every cut.

See more: glc-i-construction-functor p.9 ; gaitsgory-outline-gl2 p.34
Convention: a root is an invertible module with its square identified with the line; the bundles with punctures carry none, as they are restrictions of those of the cuts. -/
structure RootedGlobalChain : Type (max (u + 1) w) where
  /-- The chain. -/
  chain : GlobalChain.{u, w} X G
  /-- The root at a cut. -/
  root (c : GlobalCut chain.operation) : ModuleCat.{u} ((bunStack X G).p.obj (chain.cutBundle c.1 c.2))
  invertible (c : GlobalCut chain.operation) :
    Module.Invertible ((bunStack X G).p.obj (chain.cutBundle c.1 c.2)) (root c)
  /-- The pairing of a root with itself to the line at the bundle. -/
  square (c : GlobalCut chain.operation) :
    root c →ₗ[(bunStack X G).p.obj (chain.cutBundle c.1 c.2)] root c →ₗ[(bunStack X G).p.obj (chain.cutBundle c.1 c.2)]
      L.module (chain.cutBundle c.1 c.2)
  square_surjective (c : GlobalCut chain.operation) :
    Function.Surjective (TensorProduct.lift (square c))

namespace RootedGlobalChain

variable {L} {A B C : RootedGlobalChain.{u, w} L}

/-- The point of the gerbe of square roots at a cut. -/
def rootPoint (A : RootedGlobalChain.{u, w} L) (c : GlobalCut A.chain.operation) :
    SquareRootPoint L :=
  ⟨A.chain.cutBundle c.1 c.2, A.root c, A.invertible c, A.square c, A.square_surjective c⟩

/-- A morphism of chains with roots: a morphism of chains and, for every cut of the part, a base
change of the root at its lift to the root at it, over the map of bundles and compatible with the
squares.

See more: glc-i-construction-functor p.9 ; gaitsgory-outline-gl2 p.34 -/
structure Hom (A B : RootedGlobalChain.{u, w} L) where
  /-- The morphism of chains. -/
  chain : GlobalChain.Hom A.chain B.chain
  /-- The map of roots, as a morphism of the gerbe. -/
  root {D : GlobalCut A.chain.operation} {c : GlobalCut B.chain.operation}
    (h : D = c.lift chain.operation) : A.rootPoint D ⟶ B.rootPoint c
  root_point {D : GlobalCut A.chain.operation} {c : GlobalCut B.chain.operation}
    (h : D = c.lift chain.operation) :
    (root h).point = GlobalChain.cutMap chain (congrArg Subtype.val h).le

theorem Hom.ext' {f g : Hom A B} (hc : f.chain = g.chain)
    (hr : ∀ {D : GlobalCut A.chain.operation} {c : GlobalCut B.chain.operation}
      (h : D = c.lift f.chain.operation) (h' : D = c.lift g.chain.operation),
      (f.root h).root = (g.root h').root) : f = g := by
  obtain ⟨φ, r, hp⟩ := f
  obtain ⟨φ', r', hp'⟩ := g
  dsimp only at hc
  subst hc
  obtain rfl : @r = @r' := funext fun D => funext fun c => funext fun h =>
    SquareRootPoint.Hom.ext ((hp h).trans (hp' h).symm) (hr h h)
  rfl

theorem eq_of_eq_lift_id {D c : GlobalCut A.chain.operation}
    (h : D = c.lift (GlobalChain.Hom.id A.chain).operation) : D = c :=
  h.trans (Subtype.ext c.1.lift_id)

/-- The identification of the roots at equal cuts. -/
def castPoint {D c : GlobalCut A.chain.operation} (e : D = c) : A.rootPoint D ⟶ A.rootPoint c :=
  Eq.rec (motive := fun c _ => A.rootPoint D ⟶ A.rootPoint c) (𝟙 _) e

/-- The identifications of equal cuts lie over the identity of chains. -/
theorem castPoint_point {D c : GlobalCut A.chain.operation} (e : D = c)
    (h : D.1 ≤ c.1.lift (GlobalChain.Hom.id A.chain).operation) :
    (castPoint e).point = GlobalChain.cutMap (GlobalChain.Hom.id A.chain) h := by
  subst e
  exact (SquareRootPoint.id_point (A.rootPoint D)).trans (GlobalChain.cutMap_id D h).symm

/-- The identity. -/
def Hom.id (A : RootedGlobalChain.{u, w} L) : Hom A A where
  chain := GlobalChain.Hom.id A.chain
  root h := castPoint (eq_of_eq_lift_id h)
  root_point h := castPoint_point (eq_of_eq_lift_id h) _

/-- The composite. -/
def Hom.comp (f : Hom A B) (g : Hom B C) : Hom A C where
  chain := GlobalChain.Hom.comp f.chain g.chain
  root {D c} h :=
    f.root (D := D) (c := c.lift g.chain.operation)
        (h.trans (Subtype.ext (c.1.lift_comp f.chain.operation g.chain.operation))) ≫
      g.root rfl
  root_point {D c} h := by
    rw [SquareRootPoint.comp_point, f.root_point, g.root_point]
    exact (GlobalChain.cutMap_comp f.chain g.chain _ _ _).symm

/-- The composite through any cut under a cut of the last part. -/
theorem Hom.comp_root (f : Hom A B) (g : Hom B C) {D : GlobalCut A.chain.operation}
    {E : GlobalCut B.chain.operation} {c : GlobalCut C.chain.operation}
    (h : D = c.lift (Hom.comp f g).chain.operation) (h₁ : D = E.lift f.chain.operation)
    (h₂ : E = c.lift g.chain.operation) : (Hom.comp f g).root h = f.root h₁ ≫ g.root h₂ := by
  subst h₂
  rfl

theorem Hom.id_comp (f : Hom A B) : Hom.comp (Hom.id A) f = f :=
  Hom.ext' (GlobalChain.Hom.id_comp f.chain) fun {D _} h h' =>
    congrArg SquareRootPoint.Hom.root ((Hom.comp_root (Hom.id A) f h
      (Subtype.ext D.1.lift_id.symm) h').trans (Category.id_comp (f.root h')))

theorem Hom.comp_id (f : Hom A B) : Hom.comp f (Hom.id B) = f :=
  Hom.ext' (GlobalChain.Hom.comp_id f.chain) fun {_ c} h h' =>
    congrArg SquareRootPoint.Hom.root ((Hom.comp_root f (Hom.id B) h h'
      (Subtype.ext c.1.lift_id.symm)).trans (Category.comp_id (f.root h')))

theorem Hom.assoc {E : RootedGlobalChain.{u, w} L} (f : Hom A B) (g : Hom B C) (h : Hom C E) :
    Hom.comp (Hom.comp f g) h = Hom.comp f (Hom.comp g h) :=
  Hom.ext' (GlobalChain.Hom.assoc f.chain g.chain h.chain) fun {D c} e e' => by
    have e₂ : c.lift (Hom.comp g h).chain.operation =
        (c.lift h.chain.operation).lift g.chain.operation :=
      Subtype.ext (c.1.lift_comp g.chain.operation h.chain.operation)
    have e₁ : D = ((c.lift h.chain.operation).lift g.chain.operation).lift f.chain.operation :=
      e'.trans ((Subtype.ext (c.1.lift_comp f.chain.operation
        (Hom.comp g h).chain.operation)).trans (congrArg (GlobalCut.lift f.chain.operation) e₂))
    have e₁₂ : D = (c.lift h.chain.operation).lift (Hom.comp f g).chain.operation :=
      e₁.trans (Subtype.ext ((c.1.lift h.chain.operation).lift_comp f.chain.operation
        g.chain.operation).symm)
    refine congrArg SquareRootPoint.Hom.root ?_
    rw [Hom.comp_root (Hom.comp f g) h e e₁₂ rfl, Hom.comp_root f g e₁₂ e₁ rfl,
      Hom.comp_root f (Hom.comp g h) e' e₁ e₂.symm,
      Hom.comp_root g h e₂.symm rfl rfl, Category.assoc]

/-- The category of chains with roots on the curve: maps of chains with a map of roots at every cut
and its lift, composed by composing both.

See more: gaitsgory-outline-gl2 p.34 ; glc-i-construction-functor p.9
Convention: the source names the maps of the stack of modifications; here they are those of chains of them, with the square roots of the line at the cuts carried along. -/
instance category : Category (RootedGlobalChain.{u, w} L) where
  Hom := Hom
  id := Hom.id
  comp := Hom.comp
  id_comp := Hom.id_comp
  comp_id := Hom.comp_id
  assoc := Hom.assoc

variable (L)

/-- Forgetting the roots. -/
def toChain : RootedGlobalChain.{u, w} L ⥤ GlobalChain.{u, w} X G where
  obj A := A.chain
  map {A B} (f : Hom A B) := f.chain

/-- The operation of a chain with roots. -/
abbrev toOperation : RootedGlobalChain.{u, w} L ⥤ ModuleOperation.{w} :=
  toChain L ⋙ GlobalChain.toOperation

/-- The algebra of a chain with roots. -/
abbrev toAlgebra : RootedGlobalChain.{u, w} L ⥤ CommAlgCat.{u} k :=
  toChain L ⋙ GlobalChain.toAlgebra

end RootedGlobalChain

end LanglandsStatement

end
