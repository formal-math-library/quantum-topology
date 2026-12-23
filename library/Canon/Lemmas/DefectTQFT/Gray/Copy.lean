/-
Linear Gray categories with other spaces of 3-morphisms.
-/
import Canon.Lemmas.FurtherTheory.Gray.TriangulatorLaws

/-!
# Linear Gray categories with other spaces of 3-morphisms

The 3-morphisms of a linear Gray category over a field `K` can be replaced by vector spaces over
another field `k`, if these correspond to them under bijections that are linear along a homomorphism
from `k` to `K` and carry the operations to each other. The same is true with duals.

## Main definitions

* `DefectTQFT.GrayOperations.Copy`: vector spaces with operations that correspond to those of `O`.
* `DefectTQFT.GrayOperations.Copy.operations`: the operations with these spaces of 3-morphisms.

## Main results

* `DefectTQFT.GrayOperations.Copy.isLinearGrayCategory`: a copy of a linear Gray category is one.
* `DefectTQFT.GrayOperations.Copy.isLinearGrayCategoryWithDuals`: so is one with duals.
-/

universe w v u u₀ uk uK

open CategoryTheory

namespace DefectTQFT

variable {k : Type uk} {K : Type uK} [Field k] [Field K]

/-- An additive bijection that respects scalars along a homomorphism of fields is linear. -/
def linearEquivAlong (σ : k →+* K) {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W]
    [Module K W] (e : V ≃+ W) (he : ∀ (c : k) (x : V), e (c • x) = σ c • e x) :
    letI := Module.compHom W σ
    V ≃ₗ[k] W :=
  letI := Module.compHom W σ
  { e with map_smul' := he }

namespace GrayOperations

/-- A copy over the field `k` of the 3-morphisms of the operations `O` over `K`: vector spaces that
correspond to them under bijections, which are linear along `σ`, and operations that correspond to
those of `O`. -/
structure Copy (σ : k →+* K) (O : GrayOperations.{w, v, u, u₀} K False) where
  /-- The 3-morphisms of the copy. -/
  Hom₃ : ∀ {a b : O.Obj} {f g : O.Hom₁ a b}, O.Hom₂ f g → O.Hom₂ f g → Type w
  [addCommGroup : ∀ {a b : O.Obj} {f g : O.Hom₁ a b} (X X' : O.Hom₂ f g), AddCommGroup (Hom₃ X X')]
  [module : ∀ {a b : O.Obj} {f g : O.Hom₁ a b} (X X' : O.Hom₂ f g), Module k (Hom₃ X X')]
  /-- The identity of a 2-morphism. -/
  id₃ : ∀ {a b : O.Obj} {f g : O.Hom₁ a b} (X : O.Hom₂ f g), Hom₃ X X
  /-- The vertical composition. -/
  comp₃ : ∀ {a b : O.Obj} {f g : O.Hom₁ a b} {X Y W : O.Hom₂ f g},
    Hom₃ X Y →ₗ[k] Hom₃ Y W →ₗ[k] Hom₃ X W
  /-- The horizontal composition. -/
  hcomp₃ : ∀ {a b : O.Obj} {f g h : O.Hom₁ a b} {X X' : O.Hom₂ f g} {Y Y' : O.Hom₂ g h},
    Hom₃ X X' →ₗ[k] Hom₃ Y Y' →ₗ[k] Hom₃ (O.comp₂ X Y) (O.comp₂ X' Y')
  /-- The Gray product. -/
  box₃ : ∀ {a b c : O.Obj} {f f' : O.Hom₁ a b} {g g' : O.Hom₁ b c} {X X' : O.Hom₂ f f'}
    {Y Y' : O.Hom₂ g g'}, Hom₃ X X' →ₗ[k] Hom₃ Y Y' →ₗ[k] Hom₃ (O.box₂ X Y) (O.box₂ X' Y')
  /-- The tensorator. -/
  tensorator : ∀ {a b c : O.Obj} {f f' : O.Hom₁ a b} {g g' : O.Hom₁ b c} (X : O.Hom₂ f f')
    (Y : O.Hom₂ g g'), Hom₃ (O.comp₂ (O.box₂ X (O.id₂ g)) (O.box₂ (O.id₂ f') Y))
      (O.comp₂ (O.box₂ (O.id₂ f) Y) (O.box₂ X (O.id₂ g')))
  /-- The bijection with the 3-morphisms of `O`. -/
  equiv : ∀ {a b : O.Obj} {f g : O.Hom₁ a b} {X X' : O.Hom₂ f g}, Hom₃ X X' ≃+ O.Hom₃ X X'
  map_smul : ∀ {a b : O.Obj} {f g : O.Hom₁ a b} {X X' : O.Hom₂ f g} (c : k) (φ : Hom₃ X X'),
    equiv (c • φ) = σ c • equiv φ
  map_id₃ : ∀ {a b : O.Obj} {f g : O.Hom₁ a b} (X : O.Hom₂ f g), equiv (id₃ X) = O.id₃ X
  map_comp₃ : ∀ {a b : O.Obj} {f g : O.Hom₁ a b} {X Y W : O.Hom₂ f g} (φ : Hom₃ X Y)
    (ψ : Hom₃ Y W), equiv (comp₃ φ ψ) = O.comp₃ (equiv φ) (equiv ψ)
  map_hcomp₃ : ∀ {a b : O.Obj} {f g h : O.Hom₁ a b} {X X' : O.Hom₂ f g} {Y Y' : O.Hom₂ g h}
    (φ : Hom₃ X X') (ψ : Hom₃ Y Y'), equiv (hcomp₃ φ ψ) = O.hcomp₃ (equiv φ) (equiv ψ)
  map_box₃ : ∀ {a b c : O.Obj} {f f' : O.Hom₁ a b} {g g' : O.Hom₁ b c} {X X' : O.Hom₂ f f'}
    {Y Y' : O.Hom₂ g g'} (φ : Hom₃ X X') (ψ : Hom₃ Y Y'),
    equiv (box₃ φ ψ) = O.box₃ (equiv φ) (equiv ψ)
  map_tensorator : ∀ {a b c : O.Obj} {f f' : O.Hom₁ a b} {g g' : O.Hom₁ b c} (X : O.Hom₂ f f')
    (Y : O.Hom₂ g g'), equiv (tensorator X Y) = O.tensorator X Y

namespace Copy

variable {σ : k →+* K}

section

variable {O : GrayOperations.{w, v, u, u₀} K False} (C : O.Copy σ)

instance {a b : O.Obj} {f g : O.Hom₁ a b} (X X' : O.Hom₂ f g) : AddCommGroup (C.Hom₃ X X') :=
  C.addCommGroup X X'

instance {a b : O.Obj} {f g : O.Hom₁ a b} (X X' : O.Hom₂ f g) : Module k (C.Hom₃ X X') :=
  C.module X X'

/-- The objects, 1-morphisms and 2-morphisms of `O` with the 3-morphisms of a copy. -/
abbrev operations : GrayOperations.{w, v, u, u₀} k False where
  Obj := O.Obj
  Hom₁ := O.Hom₁
  Hom₂ := O.Hom₂
  Hom₃ := C.Hom₃
  id₁ := O.id₁
  comp₁ := O.comp₁
  id₂ := O.id₂
  comp₂ := O.comp₂
  box₂ := O.box₂
  id₃ := C.id₃
  comp₃ := C.comp₃
  hcomp₃ := C.hcomp₃
  box₃ := C.box₃
  tensorator := C.tensorator

/-- A realisation of the operations `O` is one of their copy. -/
def realisation (R : O.Realisation) : C.operations.Realisation :=
  letI (a b) (f g : R.G.Hom a b) : Linear k (f ⟶ g) :=
    { homModule X Y := Module.compHom (X ⟶ Y) σ
      smul_comp X Y Z c φ ψ := Linear.smul_comp X Y Z (σ c) φ ψ
      comp_smul X Y Z φ c ψ := Linear.comp_smul X Y Z φ (σ c) ψ }
  { G := R.G
    e₀ := R.e₀
    e₁ := R.e₁
    e₂ := R.e₂
    e₃ {_ _ _ _ X X'} := linearEquivAlong σ ((C.equiv (X := X) (X' := X')).trans R.e₃.toAddEquiv)
      fun c φ => (congrArg R.e₃ (C.map_smul c φ)).trans (R.e₃.map_smul (σ c) (C.equiv φ))
    map_id₁ := R.map_id₁
    map_comp₁ := R.map_comp₁
    map_id₂ := R.map_id₂
    map_comp₂ := R.map_comp₂
    map_box₂ := R.map_box₂
    map_id₃ X := (congrArg R.e₃ (C.map_id₃ X)).trans (R.map_id₃ X)
    map_comp₃ φ ψ := (congrArg R.e₃ (C.map_comp₃ φ ψ)).trans
      (R.map_comp₃ (C.equiv φ) (C.equiv ψ))
    map_hcomp₃ φ ψ := (heq_of_eq (congrArg R.e₃ (C.map_hcomp₃ φ ψ))).trans
      (R.map_hcomp₃ (C.equiv φ) (C.equiv ψ))
    map_box₃ φ ψ := (heq_of_eq (congrArg R.e₃ (C.map_box₃ φ ψ))).trans
      (R.map_box₃ (C.equiv φ) (C.equiv ψ))
    map_tensorator X Y := (heq_of_eq (congrArg R.e₃ (C.map_tensorator X Y))).trans
      (R.map_tensorator X Y) }

/-- A copy of a linear Gray category is a linear Gray category. -/
theorem isLinearGrayCategory (h : O.IsLinearGrayCategory) : C.operations.IsLinearGrayCategory :=
  h.map C.realisation

end

section Duals

variable {O : GrayDualOperations.{w, v, u, u₀} K False} (C : O.toGrayOperations.Copy σ)
  (ev : ∀ {a b : O.Obj} {f g : O.Hom₁ a b} (X : O.Hom₂ f g),
    C.Hom₃ (O.comp₂ X (O.dagger X)) (O.id₂ f))
  (coev : ∀ {a b : O.Obj} {f g : O.Hom₁ a b} (X : O.Hom₂ f g),
    C.Hom₃ (O.id₂ g) (O.comp₂ (O.dagger X) X))
  (triangulator : ∀ {a b : O.Obj} (f : O.Hom₁ a b), C.Hom₃ (O.zorro f) (O.straight f))

/-- The operations of a copy with evaluations, coevaluations and triangulators. -/
abbrev dualOperations : GrayDualOperations.{w, v, u, u₀} k False where
  toGrayOperations := C.operations
  sharp := O.sharp
  dagger := O.dagger
  ev := ev
  coev := coev
  fold := O.fold
  zorro := O.zorro
  straight := O.straight
  zorro_eq := O.zorro_eq
  straight_eq := O.straight_eq
  triangulator := triangulator

variable {ev coev triangulator}
  (map_ev : ∀ {a b : O.Obj} {f g : O.Hom₁ a b} (X : O.Hom₂ f g), C.equiv (ev X) = O.ev X)
  (map_coev : ∀ {a b : O.Obj} {f g : O.Hom₁ a b} (X : O.Hom₂ f g), C.equiv (coev X) = O.coev X)
  (map_triangulator : ∀ {a b : O.Obj} (f : O.Hom₁ a b),
    C.equiv (triangulator f) = O.triangulator f)

/-- A comparison of the operations `O` with those of a linear Gray category with duals compares
their copy with them too. -/
def comparison (R : FurtherNotions.GrayDuals.Comparison O) :
    FurtherNotions.GrayDuals.Comparison (C.dualOperations ev coev triangulator) where
  toRealisation := C.realisation R.toRealisation
  duals := R.duals
  map_sharp := R.map_sharp
  map_dagger := R.map_dagger
  map_ev X := (heq_of_eq (congrArg R.e₃ (map_ev X))).trans (R.map_ev X)
  map_coev X := (heq_of_eq (congrArg R.e₃ (map_coev X))).trans (R.map_coev X)
  map_fold := R.map_fold
  map_zorro := R.map_zorro
  map_straight := R.map_straight
  map_triangulator f := (heq_of_eq (congrArg R.e₃ (map_triangulator f))).trans
    (R.map_triangulator f)

include map_ev map_coev map_triangulator in
/-- A copy of a linear Gray category with duals is a linear Gray category with duals. -/
theorem isLinearGrayCategoryWithDuals (h : O.IsLinearGrayCategoryWithDuals) :
    (C.dualOperations ev coev triangulator).IsLinearGrayCategoryWithDuals := by
  obtain ⟨R⟩ := FurtherNotions.GrayDuals.nonempty_comparison h
  let S := C.comparison map_ev map_coev map_triangulator R
  have : Fact (C.dualOperations ev coev triangulator).toGrayOperations.IsCoherent :=
    ⟨FurtherTheory.GrayRealisation.isCoherent S.toRealisation⟩
  exact (FurtherTheory.GrayDuals.hasTriangulatorLaws S).isLinearGrayCategoryWithDuals

end Duals

end Copy

end GrayOperations

end DefectTQFT
