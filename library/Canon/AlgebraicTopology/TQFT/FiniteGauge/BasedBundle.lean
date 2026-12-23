import Canon.AlgebraicTopology.TQFT.FiniteGauge.Untwisted


open CategoryTheory MulOpposite

universe u v w w'
noncomputable section

namespace PrincipalBundle

variable (Γ : Type v) [Group Γ] [TopologicalSpace Γ] {X : Type u}
  [TopologicalSpace X] {ι : Type w}

structure BasedBundle (b : ι → X) where
  bundle : PrincipalBundle.{u} Γ X
  point : ι → bundle.E
  proj_point : ∀ i, bundle.proj (point i) = b i

namespace BasedBundle

variable {Γ} {b : ι → X}

@[ext]
structure Hom (P Q : BasedBundle Γ b) where
  hom : P.bundle ⟶ Q.bundle
  map_point : ∀ i, PrincipalBundle.Hom.toFun hom (P.point i) = Q.point i

instance category : Category.{u} (BasedBundle Γ b) where
  Hom := Hom
  id P := ⟨𝟙 P.bundle, fun _ => rfl⟩
  comp f g := ⟨f.hom ≫ g.hom, fun i =>
    (congrArg (PrincipalBundle.Hom.toFun g.hom) (f.map_point i)).trans (g.map_point i)⟩
  id_comp f := Hom.ext (Category.id_comp f.hom)
  comp_id f := Hom.ext (Category.comp_id f.hom)
  assoc f g h := Hom.ext (Category.assoc f.hom g.hom h.hom)

end BasedBundle

abbrev CircleBasedBundle := BasedBundle Γ (X := AddCircle (1 : ℝ)) fun _ : Unit => 0

abbrev BoundaryBasedBundle {Y : Type u} [TopologicalSpace Y] (φ : ι → C(AddCircle (1 : ℝ), Y)) :=
  BasedBundle Γ fun i => φ i 0

variable {Γ}

def CircleBasedBundle.HasHolonomy [DiscreteTopology Γ] (R : CircleBasedBundle Γ) (x : Γ) : Prop :=
  ∃ γ : C(unitInterval, R.bundle.E), γ 0 = R.point () ∧
    (∀ t : unitInterval, R.bundle.proj (γ t) = ((t : ℝ) : AddCircle (1 : ℝ))) ∧
    γ 1 = op x • R.point ()

structure StandardPointedBundles [DiscreteTopology Γ] {B : Type} [TopologicalSpace B]
    (U : PrincipalBundle.{0} Γ B) where
  bundle : Γ → CircleBasedBundle Γ
  hasHolonomy : ∀ g, (bundle g).HasHolonomy g
  classifyingMap : ∀ g, BundleMap (bundle g).bundle U

def cylinderBoundary : Fin 2 → C(AddCircle (1 : ℝ), unitInterval × AddCircle (1 : ℝ)) :=
  ![⟨fun z => (0, z), by fun_prop⟩, ⟨fun z => (1, z), by fun_prop⟩]

def HasHolonomyPair [DiscreteTopology Γ] (T : BoundaryBasedBundle Γ cylinderBoundary) (x g : Γ) :
    Prop :=
  (∃ γ : C(unitInterval, T.bundle.E), γ 0 = T.point 0 ∧
    (∀ t : unitInterval, T.bundle.proj (γ t) = (0, ((t : ℝ) : AddCircle (1 : ℝ)))) ∧
    γ 1 = op x • T.point 0) ∧
  ∃ δ : C(unitInterval, T.bundle.E), δ 0 = T.point 0 ∧
    (∀ t : unitInterval, T.bundle.proj (δ t) = (t, 0)) ∧ δ 1 = op g • T.point 1
def holonomyPairComp (G : Type*) [Group G] [DecidableEq G] (a b : G × G) : Option (G × G) :=
  if b.1 = a.2 * a.1 * a.2⁻¹ then some (a.1, b.2 * a.2) else none

variable (Γ) in
abbrev BasedLineBundle (b : ι → X) := BasedBundle Γ b ⥤ MetrizedLine.{w'}

end PrincipalBundle

namespace TopCat

def circleCycle : (TopCat.of (AddCircle (1 : ℝ))).SingularChain 1 :=
  Finsupp.single (((TopCat.of (AddCircle (1 : ℝ))).toSSetObjEquiv _).symm
    ⟨fun z => ((z.1 1 : ℝ) : AddCircle (1 : ℝ)),
      (AddCircle.continuous_mk' (1 : ℝ)).comp ((continuous_apply 1).comp continuous_subtype_val)⟩) 1

def HasOrientationLabel {Y : Type} [TopologicalSpace Y] {ι : Type w} [Fintype ι]
    (y : (TopCat.of Y).SingularChain 2) (φ : ι → C(AddCircle (1 : ℝ), Y)) (i : ι) (ε : ℤˣ) :
    Prop :=
  ∃ z : ι → (TopCat.of (AddCircle (1 : ℝ))).SingularChain 1,
    singularBoundary _ 1 y = ∑ j, pushChain (ofHom (φ j)) 1 (z j) ∧
    z i - (ε : ℤ) • circleCycle ∈ LinearMap.range (singularBoundary _ 1)

end TopCat
