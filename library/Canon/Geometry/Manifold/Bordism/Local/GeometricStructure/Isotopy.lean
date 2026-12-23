import Canon.Geometry.Manifold.Bordism.Local.GeometricStructure
import Mathlib.CategoryTheory.Limits.Types.End
import Mathlib.CategoryTheory.Localization.Bousfield
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Geometry.Manifold.VectorBundle.Tangent

/-!
# Geometric structures with isotopies

A fiberwise geometric structure with isotopies is a presheaf of smooth simplicial sets on the
families of `d`-dimensional manifolds on which the points of the smooth sets of morphisms act, not
only the morphisms. Every geometric structure gives one by an enriched left Kan extension.

## Main definitions

* `StructuredManifoldSite.GeometricStructureBar`: the geometric structures with isotopies, with
  their local objects and local weak equivalences.
* `StructuredManifoldSite.GeometricStructure.restriction`: simplicial presheaves on the site as
  geometric structures.
* `StructuredManifoldSite.GeometricStructure.lan`: the left Kan extension of a geometric structure.
* `StructuredManifoldSite.FEmb.FiberwiseRiemannianMetric`, `StructuredManifoldSite.friemBar`: the
  fiberwise Riemannian metrics, without and with isotopies.
-/

open CategoryTheory Limits Opposite SimplicialPresheaf MonoidalCategory
open scoped Manifold ContDiff

noncomputable section

namespace StructuredManifoldSite

variable {S : StructuredManifoldSite} {d : ℕ}

variable (S d) in
/-- `Struct_d-bar`: a `C∞sSet`-valued enriched presheaf on `FEmb_d-bar`, i.e. `F(X) ∈ C∞sSet`
and actions `φ^* : F(Y)(L) → F(X)(L)` of `L`-points, natural in `L`, unital and contravariant. -/
structure GeometricStructureBar (j : S.CartesianEmbedding) where
  /-- The smooth simplicial set `F(X)`. -/
  obj : S.FEmb d → SmoothSSet.{0}
  /-- The action `φ^* : F(Y)(L) → F(X)(L)` of a `(j L)`-point `φ : X → Y`. -/
  act {X Y : S.FEmb d} {L : CartesianSpace} :
    FEmb.BarPoint X Y (j.obj L) → ((obj Y).obj (op L) ⟶ (obj X).obj (op L))
  /-- The action is natural in `L ∈ Cart`. -/
  act_restrict {X Y : S.FEmb d} {L L' : CartesianSpace} (a : L' ⟶ L)
    (φ : FEmb.BarPoint X Y _) :
    (obj Y).map a.op ≫ act (φ.restrict (j.map a)) = act φ ≫ (obj X).map a.op
  /-- The identity point acts by the identity. -/
  act_id (X : S.FEmb d) (L : CartesianSpace) : act (FEmb.BarPoint.id X (j.obj L)) = 𝟙 _
  /-- The action is contravariant in the enriched composition. -/
  act_comp {X Y Z : S.FEmb d} {L : CartesianSpace} (φ : FEmb.BarPoint X Y (j.obj L))
    (ψ : FEmb.BarPoint Y Z (j.obj L)) : act (φ.comp ψ) = act ψ ≫ act φ

namespace GeometricStructureBar

variable {j : S.CartesianEmbedding}

/-- A morphism of `Struct_d-bar`: maps `E(X) → E'(X)` of smooth simplicial sets commuting with
the action of every `L`-point (an enriched natural transformation). -/
@[ext] structure Hom (E E' : GeometricStructureBar S d j) where
  /-- The component `E(X) → E'(X)`. -/
  app (X : S.FEmb d) : E.obj X ⟶ E'.obj X
  /-- Compatibility with the action of `L`-points. -/
  comm {X Y : S.FEmb d} {L : CartesianSpace} (φ : FEmb.BarPoint X Y (j.obj L)) :
    E.act φ ≫ (app X).app (op L) = (app Y).app (op L) ≫ E'.act φ

/-- The geometric structures with isotopies form a category under componentwise composition. -/
instance : Category (GeometricStructureBar S d j) where
  Hom := Hom
  id E := ⟨fun _ => 𝟙 _, fun _ => by rw [NatTrans.id_app, NatTrans.id_app, Category.comp_id,
    Category.id_comp]⟩
  comp f g := ⟨fun X => f.app X ≫ g.app X, fun φ => by
    rw [NatTrans.comp_app, NatTrans.comp_app, ← Category.assoc, f.comm, Category.assoc, g.comm,
      Category.assoc]⟩

/-- Morphisms of `Struct_d-bar` are determined by their components. -/
@[ext] theorem hom_ext {E E' : GeometricStructureBar S d j} {f g : E ⟶ E'}
    (h : ∀ X, f.app X = g.app X) : f = g :=
  Hom.ext (funext h)

variable (S d j) in
/-- Cofibrations of `Struct_d-bar`: `f.app X` a cofibration of `C∞sSet` (Proposition 2.5.3) for
every `X`, the injective cofibrations (unchanged by the Čech localisation). -/
def cofibrations : MorphismProperty (GeometricStructureBar S d j) :=
  fun _ _ f => ∀ X, SmoothSSet.cofibrations (f.app X)

variable (S d j) in
/-- Objectwise weak equivalences of `Struct_d-bar`: `f.app X` a weak equivalence of `C∞sSet`
(Proposition 2.5.3) for every `X`, those of the injective structure before localisation. -/
def objectwiseWeakEquivalences : MorphismProperty (GeometricStructureBar S d j) :=
  fun _ _ f => ∀ X, SmoothSSet.weakEquivalences (f.app X)

/-- Injective fibrancy in `PSh(FEmb_d-bar, C∞sSet)`: `E → ⊤` has the right lifting property
against objectwise cofibrations that are objectwise weak equivalences, lifts taken in
`Struct_d-bar` (commuting with the action of `L`-points). -/
def IsInjectivelyFibrant (E : GeometricStructureBar S d j) : Prop :=
  ∀ ⦃A B : GeometricStructureBar S d j⦄ (i : A ⟶ B), cofibrations S d j i →
    objectwiseWeakEquivalences S d j i → ∀ g : A ⟶ E, ∃ h : B ⟶ E, i ≫ h = g

variable (S d j) in
/-- The underlying `C∞sSet`-valued presheaf on `FEmb_d`, acting by `ι(ψ)^*`. -/
def toPresheaf : GeometricStructureBar S d j ⥤ SmoothSimplicialPresheaf (S.FEmb d) where
  obj E :=
    { obj X := E.obj X.unop
      map ψ :=
        { app L := E.act (FEmb.toBarPoint ψ.unop (j.obj L.unop))
          naturality L L' a := by
            have h := E.act_restrict a.unop (FEmb.toBarPoint ψ.unop (j.obj L.unop))
            have hι : (FEmb.toBarPoint ψ.unop (j.obj L.unop)).restrict (j.map a.unop) =
                FEmb.toBarPoint ψ.unop (j.obj L'.unop) := FEmb.BarPoint.ext rfl (by
              show prod.map (𝟙 _) (j.map a.unop) ≫ prod.fst ≫ ψ.unop.hom.hom.left =
                prod.fst ≫ ψ.unop.hom.hom.left
              rw [prod.map_fst_assoc, Category.id_comp])
            rw [hι] at h
            exact h }
      map_id X := NatTrans.ext <| funext fun L => by
        have hι : FEmb.toBarPoint (𝟙 X.unop) (j.obj L.unop) = FEmb.BarPoint.id X.unop _ :=
          FEmb.BarPoint.ext rfl (Category.comp_id _)
        exact (congrArg E.act hι).trans (E.act_id _ _)
      map_comp ψ ψ' := NatTrans.ext <| funext fun L => by
        have hι : FEmb.toBarPoint (ψ'.unop ≫ ψ.unop) (j.obj L.unop) =
            (FEmb.toBarPoint ψ'.unop _).comp (FEmb.toBarPoint ψ.unop _) :=
          FEmb.BarPoint.ext rfl (by
            show prod.fst ≫ ψ'.unop.hom.hom.left ≫ ψ.unop.hom.hom.left =
              prod.lift (prod.fst ≫ ψ'.unop.hom.hom.left) prod.snd ≫ prod.fst ≫
                ψ.unop.hom.hom.left
            rw [prod.lift_fst_assoc, Category.assoc])
        exact (congrArg E.act hι).trans (E.act_comp _ _) }
  map f :=
    { app X := f.app X.unop
      naturality X Y ψ := NatTrans.ext <| funext fun L => by
        exact f.comm (FEmb.toBarPoint ψ.unop (j.obj L.unop)) }

/-- The local objects of `Struct_d-bar`: injectively fibrant in `PSh(FEmb_d-bar, C∞sSet)` (for the
Proposition 2.5.3 model structure on `C∞sSet`, lifts in `Struct_d-bar`), with the Čech descent
condition for the covers of `FEmb_d`, read on the smooth singular complex. -/
def IsLocal (E : GeometricStructureBar S d j) : Prop :=
  E.IsInjectivelyFibrant ∧
    IsInfinitySheaf (FEmb.precoverage S d) ((toPresheaf S d j).obj E ⋙ SmoothSSet.singular)

variable (S d j) in
/-- Weak equivalences of `Struct_d-bar`, the local equivalences: the maps `f : E ⟶ E'` such that
composition with `f` is a bijection `[E', Z] → [E, Z]` for every local `Z`. The brackets are the
maps of the homotopy category, in which the objectwise weak equivalences are inverted.

The mapping spaces of the localisation are not needed: their components are these brackets, and
the powers of a local object by simplicial sets are local. No cofibrant replacements are taken
either: the structure represented by a family has in general none that is objectwise cofibrant. -/
def weakEquivalences : MorphismProperty (GeometricStructureBar S d j) :=
  ((ObjectProperty.map IsLocal (objectwiseWeakEquivalences S d j).Q).isLocal).inverseImage
    (objectwiseWeakEquivalences S d j).Q

end GeometricStructureBar

namespace GeometricStructure

variable (F : S.GeometricStructure d) (X : S.FEmb d)

/-- The functor `N ↦ FEmb_d-bar(X, N)(L) × F(N')_n`, covariant in `N` through `ι`. -/
abbrev lanBifunctorObj (L : S.C) (n : SimplexCategoryᵒᵖ) (N' : (S.FEmb d)ᵒᵖ) :
    S.FEmb d ⥤ Type where
  obj N := FEmb.BarPoint X N L × (F.obj N').obj n
  map ψ := ↾fun p => (p.1.comp (FEmb.toBarPoint ψ L), p.2)
  map_id N := ConcreteCategory.hom_ext _ _ fun p => by
    show (p.1.comp (FEmb.toBarPoint (𝟙 N) L), p.2) = p
    have hι : FEmb.toBarPoint (𝟙 N) L = FEmb.BarPoint.id N L :=
      FEmb.BarPoint.ext rfl (Category.comp_id _)
    rw [hι]
    exact Prod.ext p.1.comp_id rfl
  map_comp ψ ψ' := ConcreteCategory.hom_ext _ _ fun p => by
    show (p.1.comp (FEmb.toBarPoint (ψ ≫ ψ') L), p.2) =
      ((p.1.comp (FEmb.toBarPoint ψ L)).comp (FEmb.toBarPoint ψ' L), p.2)
    have hι : FEmb.toBarPoint (ψ ≫ ψ') L = (FEmb.toBarPoint ψ L).comp (FEmb.toBarPoint ψ' L) :=
      FEmb.BarPoint.ext rfl (by
        show prod.fst ≫ ψ.hom.hom.left ≫ ψ'.hom.hom.left =
          prod.lift (prod.fst ≫ ψ.hom.hom.left) prod.snd ≫ prod.fst ≫ ψ'.hom.hom.left
        rw [prod.lift_fst_assoc, Category.assoc])
    rw [hι]
    exact Prod.ext (FEmb.BarPoint.assoc _ _ _).symm rfl

/-- The bifunctor `(N', N) ↦ FEmb_d-bar(X, N)(L) × F(N')_n`, covariant in `N` through `ι`. -/
abbrev lanBifunctor (L : S.C) (n : SimplexCategoryᵒᵖ) : (S.FEmb d)ᵒᵖ ⥤ S.FEmb d ⥤ Type where
  obj N' := F.lanBifunctorObj X L n N'
  map ψ :=
    { app N := ↾fun p => (p.1, (F.map ψ).app n p.2) }
  map_id N' := by
    refine NatTrans.ext (funext fun N => ConcreteCategory.hom_ext _ _ fun p => ?_)
    show (p.1, (F.map (𝟙 N')).app n p.2) = p
    rw [F.map_id]
    rfl
  map_comp ψ ψ' := by
    refine NatTrans.ext (funext fun N => ConcreteCategory.hom_ext _ _ fun p => ?_)
    show (p.1, (F.map (ψ ≫ ψ')).app n p.2) = (p.1, (F.map ψ').app n ((F.map ψ).app n p.2))
    rw [F.map_comp]
    rfl

/-- `(Lan F)(X)(L) = ∫^N FEmb_d-bar(X, N)(L) × F(N)`, levelwise Mathlib's coend in `Type`. -/
def lanSSet (L : S.C) : SSet.{0} where
  obj n := Types.coend (F.lanBifunctor X L n)
  map f := ↾Quot.map (fun a => ⟨a.1, a.2.1, (F.obj (op a.1)).map f a.2.2⟩) (by
    rintro _ _ ⟨ψ, ⟨χ, s⟩⟩
    refine (Types.coendRel_iff _ _ _ _ _).2 ⟨ψ, (χ, (F.obj _).map f s), ?_, rfl⟩
    show (χ, (F.map ψ.op).app _ ((F.obj _).map f s)) =
      (χ, (F.obj _).map f ((F.map ψ.op).app _ s))
    rw [NatTrans.naturality_apply])
  map_id _ := ConcreteCategory.hom_ext _ _ fun x => by
    induction x using Quot.ind with
    | mk b =>
      obtain ⟨N, χ, s⟩ := b
      exact congrArg (Quot.mk _) (Sigma.ext rfl (heq_of_eq (Prod.ext rfl
        (by dsimp only; rw [Functor.map_id_apply]))))
  map_comp _ _ := ConcreteCategory.hom_ext _ _ fun x => by
    induction x using Quot.ind with
    | mk b =>
      obtain ⟨N, χ, s⟩ := b
      exact congrArg (Quot.mk _) (Sigma.ext rfl (heq_of_eq (Prod.ext rfl
        (by dsimp only; rw [Functor.map_comp_apply]))))

/-- `L ↦ (Lan F)(X)(L)` on `StMan`, functorial by restriction of `L`-points. This is only the
object-value `(Lan F)(X)`, extended from `Cart` to `StMan`: the printed smooth simplicial set is
`j.toFunctor.op ⋙ F.lanPresheaf X`, the object of `F.lan j` at `X`, and the enriched action is
`(F.lan j).act`. -/
def lanPresheaf : S.Cᵒᵖ ⥤ SSet.{0} where
  obj L := F.lanSSet X L.unop
  map a := NatTrans.mk (fun _ => ↾Quot.map (fun b => ⟨b.1, b.2.1.restrict a.unop, b.2.2⟩) (by
      rintro _ _ ⟨ψ, ⟨χ, s⟩⟩
      refine (Types.coendRel_iff _ _ _ _ _).2 ⟨ψ, (χ.restrict a.unop, s), rfl, ?_⟩
      exact Prod.ext (by
        show (χ.restrict a.unop).comp _ = (χ.comp _).restrict a.unop
        have hι {L L' : S.C} (b : L' ⟶ L) :
            (FEmb.toBarPoint ψ L).restrict b = FEmb.toBarPoint ψ L' :=
          FEmb.BarPoint.ext rfl (by
            show prod.map (𝟙 _) b ≫ prod.fst ≫ ψ.hom.hom.left = prod.fst ≫ ψ.hom.hom.left
            rw [prod.map_fst_assoc, Category.id_comp])
        rw [← hι a.unop]
        exact (FEmb.BarPoint.restrict_comp _ _ _).symm) rfl))
    (by intros; refine ConcreteCategory.hom_ext _ _ fun x => ?_; induction x using Quot.ind; rfl)
  map_id _ := NatTrans.ext <| funext fun _ => ConcreteCategory.hom_ext _ _ fun x => by
    induction x using Quot.ind with | mk b => ?_
    obtain ⟨N, χ, s⟩ := b
    refine congrArg (Quot.mk _) (Sigma.ext rfl (heq_of_eq
      (Prod.ext (FEmb.BarPoint.ext rfl ?_) rfl)))
    simp only [FEmb.BarPoint.restrict, unop_id]
    rw [prod.map_id_id, Category.id_comp]
  map_comp _ _ := NatTrans.ext <| funext fun _ => ConcreteCategory.hom_ext _ _ fun x => by
    induction x using Quot.ind with | mk b => ?_
    obtain ⟨N, χ, s⟩ := b
    refine congrArg (Quot.mk _) (Sigma.ext rfl (heq_of_eq
      (Prod.ext (FEmb.BarPoint.ext rfl ?_) rfl)))
    simp only [FEmb.BarPoint.restrict, unop_comp]
    rw [prod.map_map_assoc, Category.comp_id]

/-- The enriched left Kan extension `Lan F ∈ Struct_d-bar` of `F` along `FEmb_d ↪ FEmb_d-bar`:
`φ^*[N, χ, s] = [N, χ ∘ φ, s]`. -/
def lan (j : S.CartesianEmbedding) : GeometricStructureBar S d j where
  obj X := j.toFunctor.op ⋙ F.lanPresheaf X
  act φ := NatTrans.mk (fun _ => ↾Quot.map (fun b => ⟨b.1, φ.comp b.2.1, b.2.2⟩) (by
      rintro _ _ ⟨ψ, ⟨χ, s⟩⟩
      refine (Types.coendRel_iff _ _ _ _ _).2 ⟨ψ, (φ.comp χ, s), rfl, ?_⟩
      exact Prod.ext (FEmb.BarPoint.assoc _ _ _) rfl))
    (by intros; refine ConcreteCategory.hom_ext _ _ fun x => ?_; induction x using Quot.ind; rfl)
  act_restrict a φ := NatTrans.ext <| funext fun _ => ConcreteCategory.hom_ext _ _ fun x => by
    induction x using Quot.ind with | mk b => ?_
    obtain ⟨N, χ, s⟩ := b
    exact congrArg (Quot.mk _) (Sigma.ext rfl (heq_of_eq
      (Prod.ext (FEmb.BarPoint.restrict_comp _ _ _).symm rfl)))
  act_id _ _ := NatTrans.ext <| funext fun _ => ConcreteCategory.hom_ext _ _ fun x => by
    induction x using Quot.ind with | mk b => ?_
    obtain ⟨N, χ, s⟩ := b
    exact congrArg (Quot.mk _) (Sigma.ext rfl (heq_of_eq
      (Prod.ext (FEmb.BarPoint.id_comp _) rfl)))
  act_comp _ _ := NatTrans.ext <| funext fun _ => ConcreteCategory.hom_ext _ _ fun x => by
    induction x using Quot.ind with | mk b => ?_
    obtain ⟨N, χ, s⟩ := b
    exact congrArg (Quot.mk _) (Sigma.ext rfl (heq_of_eq
      (Prod.ext (FEmb.BarPoint.assoc _ _ _) rfl)))

end GeometricStructure

namespace GeometricStructure

variable (S d) in
/-- `T^* : PSh_Δ(StMan) → Struct_d`, precomposition with the total-space functor
`(p : M → U) ↦ M`. -/
def restriction : (S.Cᵒᵖ ⥤ SSet.{0}) ⥤ S.GeometricStructure d :=
  (Functor.whiskeringLeft _ _ _).obj (FEmb.total S d).op

end GeometricStructure

namespace FEmb

variable (X : S.FEmb d)

/-- Smooth Riemannian metrics on the total space `ℜ(M)` of `X = (p : M → U)`. -/
abbrev TotalMetric : Type :=
  Bundle.ContMDiffRiemannianMetric (𝓡 (S.reduction.obj X.arrow.left).dim) ∞
    (EuclideanSpace ℝ (Fin (S.reduction.obj X.arrow.left).dim))
    fun x : S.reduction.obj X.arrow.left => TangentSpace (𝓡 (S.reduction.obj X.arrow.left).dim) x

/-- `v ∈ T_x M` is vertical, `v ∈ ker(T_x p)`, for `p = ℜ(M → U)`. -/
def IsVertical {x : S.reduction.obj X.arrow.left}
    (v : TangentSpace (𝓡 (S.reduction.obj X.arrow.left).dim) x) : Prop :=
  mfderiv (𝓡 (S.reduction.obj X.arrow.left).dim) (𝓡 (S.reduction.obj X.arrow.right).dim)
    (S.reduction.map X.arrow.hom) x v = 0

/-- Two metrics on `M` are equivalent when they agree on pairs of vertical vectors. -/
def verticalSetoid : Setoid X.TotalMetric where
  r g g' := ∀ (x : S.reduction.obj X.arrow.left) (v w : TangentSpace _ x), X.IsVertical v →
    X.IsVertical w → g.inner x v w = g'.inner x v w
  iseqv := ⟨fun _ _ _ _ _ _ => rfl, fun h x v w hv hw => (h x v w hv hw).symm,
    fun h h' x v w hv hw => (h x v w hv hw).trans (h' x v w hv hw)⟩

/-- `FRiem_d(p)`: metrics on `ker(Tp)`, as ambient metrics on `M` modulo agreement on `ker(Tp)`. -/
abbrev FiberwiseRiemannianMetric : Type := Quotient X.verticalSetoid

/-- `G` on `M` restricts on `ker(Tp)` to the pullback `(f, g)^* H`, `(T f v, T f w) ↦ H`. -/
def IsMetricPullback {X Y : S.FEmb d} (φ : X ⟶ Y) (G : X.TotalMetric) (H : Y.TotalMetric) :
    Prop :=
  ∀ (x : S.reduction.obj X.arrow.left) (v w : TangentSpace _ x), X.IsVertical v →
    X.IsVertical w →
      G.inner x v w = H.inner _
        (mfderiv (𝓡 _) (𝓡 (S.reduction.obj Y.arrow.left).dim)
          (S.reduction.map φ.hom.hom.left) x v)
        (mfderiv (𝓡 _) (𝓡 (S.reduction.obj Y.arrow.left).dim)
          (S.reduction.map φ.hom.hom.left) x w)

/-- The underlying presheaf on `StMan` of `FRiem_d-bar(X)`: classes `[N, G, χ]`, `χ` an
`L`-point of `FEmb_d-bar(X, N)`, modulo `(N, ψ^* G', χ) ∼ (P, G', ψ ∘ χ)` for `ψ : N → P` in
`FEmb_d`. -/
def friemBarPresheaf : S.Cᵒᵖ ⥤ Type where
  obj L := Quot fun (a b : Σ N : S.FEmb d, N.TotalMetric × BarPoint X N L.unop) =>
    ∃ ψ : a.1 ⟶ b.1, b.2.2.base = a.2.2.base ≫ ψ.hom.hom.right ∧
      b.2.2.total = a.2.2.total ≫ ψ.hom.hom.left ∧ IsMetricPullback ψ a.2.1 b.2.1
  map a := ↾Quot.map (fun b => ⟨b.1, b.2.1, b.2.2.restrict a.unop⟩) (by
    rintro ⟨N, G, χ⟩ ⟨P, G', χ'⟩ ⟨ψ, h1, h2, h3⟩
    refine ⟨ψ, h1, ?_, h3⟩
    dsimp only at h2
    simp only [BarPoint.restrict, h2, Category.assoc])
  map_id _ := ConcreteCategory.hom_ext _ _ fun x => by
    induction x using Quot.ind with | mk b => ?_
    obtain ⟨N, G, χ⟩ := b
    refine congrArg (Quot.mk _) (Sigma.ext rfl (heq_of_eq (Prod.ext rfl (BarPoint.ext rfl ?_))))
    simp only [BarPoint.restrict, unop_id]
    rw [prod.map_id_id, Category.id_comp]
  map_comp _ _ := ConcreteCategory.hom_ext _ _ fun x => by
    induction x using Quot.ind with | mk b => ?_
    obtain ⟨N, G, χ⟩ := b
    refine congrArg (Quot.mk _) (Sigma.ext rfl (heq_of_eq (Prod.ext rfl (BarPoint.ext rfl ?_))))
    simp only [BarPoint.restrict, unop_comp]
    rw [prod.map_map_assoc, Category.comp_id]

end FEmb

variable (S d) in
/-- `FRiem_d-bar ∈ Struct_d-bar`: `X ↦` the constant-simplicial smooth set
`L ↦ friemBarPresheaf X (j L)`, an `L`-point `φ` acting by `[N, G, χ] ↦ [N, G, χ ∘ φ]`. -/
def friemBar (j : S.CartesianEmbedding) : GeometricStructureBar S d j where
  obj X := j.toFunctor.op ⋙ X.friemBarPresheaf ⋙ Functor.const SimplexCategoryᵒᵖ
  act φ := (Functor.const SimplexCategoryᵒᵖ).map (↾Quot.map
    (fun b => ⟨b.1, b.2.1, φ.comp b.2.2⟩) (by
      rintro ⟨N, G, χ⟩ ⟨P, G', χ'⟩ ⟨ψ, h1, h2, h3⟩
      refine ⟨ψ, ?_, ?_, h3⟩
      all_goals dsimp only at h1 h2
      · simp only [FEmb.BarPoint.comp, h1, Category.assoc]
      · simp only [FEmb.BarPoint.comp, h2, Category.assoc]))
  act_restrict a φ := NatTrans.ext <| funext fun _ => ConcreteCategory.hom_ext _ _ fun x => by
    induction x using Quot.ind with | mk b => ?_
    obtain ⟨N, G, χ⟩ := b
    exact congrArg (Quot.mk _) (Sigma.ext rfl (heq_of_eq
      (Prod.ext rfl (FEmb.BarPoint.restrict_comp _ _ _).symm)))
  act_id _ _ := NatTrans.ext <| funext fun _ => ConcreteCategory.hom_ext _ _ fun x => by
    induction x using Quot.ind with | mk b => ?_
    obtain ⟨N, G, χ⟩ := b
    exact congrArg (Quot.mk _) (Sigma.ext rfl (heq_of_eq
      (Prod.ext rfl (FEmb.BarPoint.id_comp _))))
  act_comp _ _ := NatTrans.ext <| funext fun _ => ConcreteCategory.hom_ext _ _ fun x => by
    induction x using Quot.ind with | mk b => ?_
    obtain ⟨N, G, χ⟩ := b
    exact congrArg (Quot.mk _) (Sigma.ext rfl (heq_of_eq
      (Prod.ext rfl (FEmb.BarPoint.assoc _ _ _))))

end StructuredManifoldSite
