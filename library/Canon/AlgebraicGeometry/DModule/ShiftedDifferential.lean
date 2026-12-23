import Canon.AlgebraicGeometry.Prestack.FormalCompletion
import Canon.AlgebraicGeometry.DModule.DeRhamStack
import Canon.AlgebraicGeometry.Prestack.QuasiCoherent.ModuleCategory.IndCohAction
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.Algebra.Homology.DerivedCategory.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.CoherentIso
import Mathlib.CategoryTheory.Functor.Derived.LeftDerived
import Mathlib.CategoryTheory.Functor.Derived.RightDerived
import Mathlib.CategoryTheory.Subfunctor.Image
import Mathlib.RingTheory.Nilpotent.Lemmas

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Opposite
  Simplicial SSet

noncomputable section

namespace CategoryTheory.Functor

/-- The two kinds of total derived functor: left (`*`-inverse images) and right (`*`-direct
images).
See more: Gaitsgory, Recent progress in geometric Langlands theory, §1.3.5, unnumbered.
Catalogue: rt-not-convention-functors-between-sheaf-d-module-categories-derive. -/
inductive DerivedSide
  /-- The total left derived functor (`*`-inverse images). -/
  | left
  /-- The total right derived functor (`*`-direct images). -/
  | right

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B] [HasDerivedCategory A]
  [HasDerivedCategory B]

/-- The convention that a functor `F : A ⥤ B` between abelian categories of sheaves or D-modules
means its derived functor: `G : D(A) ⥤ D(B)` is the total left (resp. right) derived functor of
`K(F) ⋙ Q` along the localisation `Q` at quasi-isomorphisms, with its universal 2-cell.
See more: Gaitsgory, Recent progress in geometric Langlands theory, §1.3.5, unnumbered.
Catalogue: rt-not-convention-functors-between-sheaf-d-module-categories-derive. -/
def IsDerivedFunctorOf (G : DerivedCategory A ⥤ DerivedCategory B) (F : A ⥤ B) [F.Additive]
    (s : DerivedSide) : Prop :=
  match s with
  | DerivedSide.right => ∃ α : F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q ⟶
      DerivedCategory.Q ⋙ G, G.IsRightDerivedFunctor α (HomologicalComplex.quasiIso A _)
  | DerivedSide.left => ∃ α : DerivedCategory.Q ⋙ G ⟶
      F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q,
      G.IsLeftDerivedFunctor α (HomologicalComplex.quasiIso A _)

end CategoryTheory.Functor

namespace AlgebraicGeometry

variable (k V : Type u) [Field k] [AddCommGroup V] [Module k V]

/-- The formal completion `V0^∧` of a `k`-vector space `V` at the origin, as a commutative group
object of prestacks over `k`: `Spec A ↦ Hom_k(V^*, nil A)`, the points `V^* → A` of
`V = Spec Sym(V^*)` that vanish on `Spec A_red`, with pointwise addition.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §2.5.6, prose.
Catalogue: rt-def-formal-completion-vector-space-origin. -/
def formalCompletionAtZero : CommAlgCat.{u} k ⥤ AddCommGrpCat.{u} where
  obj A := .of (Module.Dual k V →ₗ[k] (nilradical A).restrictScalars k)
  map {A B} f := AddCommGrpCat.ofHom <| AddMonoidHom.mk' (fun g =>
    LinearMap.codRestrict _ (f.hom.toLinearMap ∘ₗ ((nilradical A).restrictScalars k).subtype)
      (fun x => mem_nilradical.mpr ((mem_nilradical.mp x.2).map f.hom)) ∘ₗ g)
    (fun g g' => LinearMap.comp_add g g' _)
  map_id _ := by ext; rfl
  map_comp _ _ := by ext; rfl

namespace AffineScheme

variable (Y : AffineScheme.{u}ᵒᵖ ⥤ Type u)

/-- The `n`-fold power `Yⁿ : S ↦ Y(S)ⁿ` of a prestack.
See more: Beilinson–Drinfeld, *Quantization of Hitchin's integrable system and Hecke eigensheaves*,
§7.10.7, unnumbered.
Catalogue: rt-def-formal-neighborhoods-v-n-diagonal-their-projections. -/
def power (n : ℕ) : AffineScheme.{u}ᵒᵖ ⥤ Type u where
  obj S := Fin n → Y.obj S
  map g := ↾fun y i => Y.map g (y i)
  map_id _ := by
    ext
    simp only [CategoryTheory.Functor.map_id, id_apply, TypeCat.hom_ofHom,
      TypeCat.Fun.toFun_apply, TypeCat.Fun.coe_mk]
  map_comp _ _ := by
    ext
    simp only [Functor.map_comp, comp_apply, TypeCat.hom_ofHom, TypeCat.Fun.toFun_apply,
      TypeCat.Fun.coe_mk]

/-- The diagonal `Y → Yⁿ`.
See more: Beilinson–Drinfeld, *Quantization of Hitchin's integrable system and Hecke eigensheaves*,
§7.10.7, unnumbered.
Catalogue: rt-def-formal-neighborhoods-v-n-diagonal-their-projections. -/
def diagonal (n : ℕ) : Y ⟶ power Y n where
  app _ := ↾fun y _ => y
  naturality _ _ _ := rfl

/-- `V<n>`: the formal completion of `Yⁿ` along the diagonal `Y ⊂ Yⁿ`.
See more: Beilinson–Drinfeld, *Quantization of Hitchin's integrable system and Hecke eigensheaves*,
§7.10.7, unnumbered.
Catalogue: rt-def-formal-neighborhoods-v-n-diagonal-their-projections. -/
def diagonalNeighborhood (n : ℕ) : Subfunctor (power Y n) := formalCompletion (diagonal Y n)

/-- The projection `V<n> → V<m>` induced by `σ : Fin m → Fin n`, `(yᵢ) ↦ (y_{σ j})`:
`p₁₂, p₂₃, p₁₃ : V<3> → V<2>` are `σ = ![0, 1], ![1, 2], ![0, 2]`.
See more: Beilinson–Drinfeld, *Quantization of Hitchin's integrable system and Hecke eigensheaves*,
§7.10.7, unnumbered.
Catalogue: rt-def-formal-neighborhoods-v-n-diagonal-their-projections. -/
def diagonalNeighborhood.proj {m n : ℕ} (σ : Fin m → Fin n) :
    (diagonalNeighborhood Y n).toFunctor ⟶ (diagonalNeighborhood Y m).toFunctor :=
  Subfunctor.lift ((diagonalNeighborhood Y n).ι ≫ { app _ := ↾fun y j => y (σ j) }) (by
    rintro S _ ⟨x, rfl⟩ T g hT
    obtain ⟨y, hy⟩ := x.2 g hT
    exact ⟨y, funext fun j => congrFun hy (σ j)⟩)

/-- The projection `pᵢ : V<n> → Y` to the `i`-th factor (`p₁, p₂ : V<2> → V`).
See more: Beilinson–Drinfeld, *Quantization of Hitchin's integrable system and Hecke eigensheaves*,
§7.10.7, unnumbered.
Catalogue: rt-def-formal-neighborhoods-v-n-diagonal-their-projections. -/
def diagonalNeighborhood.eval {n : ℕ} (i : Fin n) : (diagonalNeighborhood Y n).toFunctor ⟶ Y :=
  (diagonalNeighborhood Y n).ι ≫ { app _ := ↾fun y => y i }

variable {Y} in
/-- The completion map `f̂ : Y → Z^∧_Y` of `Z` along `f : Y → Z`, where
`Z^∧_Y = Y_dR ×_{Z_dR} Z` is `relativeDeRham f` (maps `S → Z` with a lift `S_red → Y`):
`y ↦ (y|_{S_red}, f y)`, the square being the naturality of `Y → Y_dR`.
See more: Ben-Zvi–Sakellaridis–Venkatesh, Relative Langlands duality, §18.1.2, unnumbered.
Catalogue: rt-def-category-relative-flat-connections-flat. -/
def toFormalCompletion {Z : AffineScheme.{u}ᵒᵖ ⥤ Type u} (f : Y ⟶ Z) :
    Y ⟶ relativeDeRham f :=
  pullback.lift (toDeRham Y) f (by
    ext S y
    exact (NatTrans.naturality_apply f _ _).trans
      (congrArg _ (NatTrans.naturality_apply f _ y)))

end AffineScheme

namespace AffineQCohAction

variable {V : SSet.{u + 1}} {μ : V.MonoidalData} {Q : AffineQCoh.{w} V μ}
  {D : AffineIndCoh.{w} AffineScheme.{u} V μ} (A : AffineQCohAction Q D) (ω : D.DualizingSheaf)
  {Y Z : AffineScheme.{u}ᵒᵖ ⥤ Type u}

/-- The category `Flat(Y/Z)` of relative flat connections of `f : Y → Z`: the fibre product of
`Υ_Y : QC(Y) → QC^!(Y)` and `f̂^! : QC^!(Z^∧_Y) → QC^!(Y)`, with `Z^∧_Y = Y_dR ×_{Z_dR} Z` the
completion of `Z` along `f` (`relativeDeRham f`), i.e. triples `(F, M, φ)` with
`φ : Υ_Y F ≃ f̂^! M` an equivalence in `QC^!(Y)` (`J` the walking isomorphism).
See more: Ben-Zvi–Sakellaridis–Venkatesh, Relative Langlands duality, §18.1.2, unnumbered.
Catalogue: rt-def-category-relative-flat-connections-flat. -/
def relativeFlat (f : Y ⟶ Z) : SSet.{u + 1} :=
  pullback (lift (lift (const (coherentIso.x₀ : coherentIso.{u + 1} _⦋0⦌)) (𝟙 _) ≫
      (ihom.ev _).app (D.qcohShriek Y))
    (lift (const coherentIso.x₁) (𝟙 _) ≫ (ihom.ev _).app (D.qcohShriek Y)))
    (A.upsilon Y ω ⊗ₘ D.shriekPrestack (AffineScheme.toFormalCompletion f))

/-- The forgetful functor `Flat(Y/Z) → QC(Y)`, `(F, M, φ) ↦ F`.
See more: Ben-Zvi–Sakellaridis–Venkatesh, Relative Langlands duality, §18.1.2, unnumbered.
Catalogue: rt-def-category-relative-flat-connections-flat. -/
def relativeFlat.oblv (f : Y ⟶ Z) : A.relativeFlat ω f ⟶ Q.qcoh Y :=
  pullback.snd _ _ ≫ fst _ _

/-- The functor `Flat(Y/Z) → QC^!(Z^∧_Y)`, `(F, M, φ) ↦ M`.
See more: Ben-Zvi–Sakellaridis–Venkatesh, Relative Langlands duality, §18.1.2, unnumbered.
Catalogue: rt-def-category-relative-flat-connections-flat. -/
def relativeFlat.toCompletion (f : Y ⟶ Z) :
    A.relativeFlat ω f ⟶ D.qcohShriek (AffineScheme.relativeDeRham f) :=
  pullback.snd _ _ ≫ snd _ _

variable (Y) in
/-- The category `H(Y) = Flat(Δ : Y → Y × Y)` of shifted differential operators on `Y`: sheaves
on the formal neighbourhood of the diagonal that are quasi-coherent after `!`-pullback to `Y`.
See more: Ben-Zvi–Sakellaridis–Venkatesh, Relative Langlands duality, Definition 18.1.6.
Catalogue: rt-def-category-h-shifted-differential-operators. -/
def shiftedDifferentialOperators : SSet.{u + 1} :=
  A.relativeFlat ω (lift (𝟙 Y) (𝟙 Y) : Y ⟶ Y ⊗ Y)

end AffineQCohAction

end AlgebraicGeometry
