import Canon.AlgebraicTopology.Operad.Basic
import Canon.AlgebraicTopology.Operad.Endomorphism
import Canon.AlgebraicTopology.LoopSpace.Recognition
import Canon.AlgebraicTopology.Spectrum.LSpectrum.LSpace
import Mathlib.CategoryTheory.Action.Basic
import Mathlib.AlgebraicTopology.ModelCategory.Basic
import Mathlib.AlgebraicTopology.SingularSet
import Mathlib.Topology.Homotopy.Contractible

universe u

open CategoryTheory Opposite HomotopicalAlgebra
open scoped Topology Topology.Homotopy

/-- A *`Σ`-object* in `V`: objects `A[n]`, `n ≥ 0`, each with an action of `Σₙ`.
See more: Rezk, Notes on the Hopkins–Miller theorem, §22.2, unnumbered.
Catalogue: ht-def-free-object. -/
abbrev ActionSigmaObject (V : Type*) [Category V] := ∀ n : ℕ, Action V (Equiv.Perm (Fin n))

/-- A `Σ`-object `A` of simplicial sets is *`Σ`-free* if each `A[n]` is a free `Σₙ`-simplicial set:
`σ · x = x` for a simplex `x` of `A[n]` (in any degree) forces `σ = 1`.
See more: Rezk, Notes on the Hopkins–Miller theorem, §22.2, unnumbered.
Catalogue: ht-def-free-object. -/
def ActionSigmaObject.IsSigmaFree (A : ActionSigmaObject SSet.{u}) : Prop :=
  ∀ (n : ℕ) (k : SimplexCategoryᵒᵖ) (σ : Equiv.Perm (Fin n)) (x : (A n).V.obj k),
    ((A n).ρ σ).app k x = x → σ = 1

/-- A `G`-operad `𝒞` is *`Σ`-free* if each `𝒞(j) → 𝒞(j)/Σⱼ` is a principal `Σⱼ`-bundle: every `c`
has an open `V ∋ c` with `σV ∩ V = ∅` for `σ ≠ 1` (local triviality for the finite group `Σⱼ`;
it forces a free action). `Σⱼ` commutes with `G` by `GOperad.smul_relabel`.
See more: Lewis–May–Steinberger, Equivariant stable homotopy theory, Definition 1.2 (p. 352).
Catalogue: ht-def-free-operad. -/
def GOperad.IsSigmaFree {G : Type*} [Group G] [TopologicalSpace G] (C : GOperad.{u} G) : Prop :=
  ∀ (j : ℕ) (c : C.ops j), ∃ V : Set (C.ops j), IsOpen V ∧ c ∈ V ∧
    ∀ σ : Equiv.Perm (Fin j), σ ≠ 1 → Disjoint (C.relabel σ '' V) V

/-- A *simplicial operad* (an operad in `(SSet, ×)`, products being levelwise): discrete operads
`A_m` in Rezk's sense, `A_m[0]` arbitrary (`level`), and operad maps `θ^* : A_m → A_{m'}` (`map`)
for `θ : m ⟶ m'` in `Δᵒᵖ`.
See more: Rezk, Notes on the Hopkins–Miller theorem, §22.2, unnumbered.
Catalogue: ht-con-model-category-structure-on-simplicial-operads. -/
structure SimplicialOperad where
  level : SimplexCategoryᵒᵖ → UnreducedOperad.{u}
  discrete : ∀ m n, DiscreteTopology ((level m).ops n)
  map : ∀ {m m' : SimplexCategoryᵒᵖ}, (m ⟶ m') → (level m).Hom (level m')
  map_id : ∀ m n x, (map (𝟙 m)).app n x = x
  map_comp : ∀ {m m' m'' : SimplexCategoryᵒᵖ} (f : m ⟶ m') (g : m' ⟶ m'') n x,
    (map (f ≫ g)).app n x = (map g).app n ((map f).app n x)

namespace SimplicialOperad

variable (A : SimplicialOperad.{u})

/-- The simplicial set `A[n]` of `n`-ary operations.
See more: Rezk, Notes on the Hopkins–Miller theorem, §22.2, unnumbered.
Catalogue: ht-con-model-category-structure-on-simplicial-operads. -/
def arity (n : ℕ) : SSet.{u} where
  obj m := (A.level m).ops n
  map f := TypeCat.ofHom fun x => (A.map f).app n x
  map_id m := by ext x; exact A.map_id m n x
  map_comp f g := by ext x; exact A.map_comp f g n x

/-- The underlying `Σ`-object `n ↦ A[n]` of a simplicial operad, `σ` acting by relabelling.
See more: Rezk, Notes on the Hopkins–Miller theorem, §22.2, unnumbered.
Catalogue: ht-def-free-object. -/
def toSigmaObject : ActionSigmaObject SSet.{u} := fun n =>
  { V := A.arity n
    ρ := { toFun := fun σ => { app := fun m => TypeCat.ofHom ((A.level m).relabel σ)
                               naturality := fun _ _ f => by
                                 ext x; exact ((A.map f).map_relabel σ x).symm }
           map_one' := SSet.hom_ext fun m => by ext x; exact (A.level m).relabel_refl x
           map_mul' := fun σ τ => SSet.hom_ext fun m => by
             ext x; exact (A.level m).relabel_trans τ σ x } }

/-- A simplicial operad is *`Σ`-free* if its underlying `Σ`-object is.
See more: Rezk, Notes on the Hopkins–Miller theorem, §22.2, unnumbered.
Catalogue: ht-def-free-object. -/
def IsSigmaFree : Prop := A.toSigmaObject.IsSigmaFree

/-- A map of simplicial operads: operad maps `f_m : A_m → B_m` commuting with every `θ^*`.
See more: Rezk, Notes on the Hopkins–Miller theorem, §22.2, unnumbered.
Catalogue: ht-con-model-category-structure-on-simplicial-operads. -/
structure Hom (A B : SimplicialOperad.{u}) where
  app : ∀ m, (A.level m).Hom (B.level m)
  naturality : ∀ {m m' : SimplexCategoryᵒᵖ} (θ : m ⟶ m') n x,
    (app m').app n ((A.map θ).app n x) = (B.map θ).app n ((app m).app n x)

/-- The category `s oper` of simplicial operads.
See more: Rezk, Notes on the Hopkins–Miller theorem, §22.2, unnumbered.
Catalogue: ht-con-model-category-structure-on-simplicial-operads. -/
instance : Category SimplicialOperad.{u} where
  Hom := Hom
  id _ := ⟨fun _ => ⟨fun _ => .id _, rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩, fun _ _ _ => rfl⟩
  comp f g := ⟨fun m => ⟨fun n => ((g.app m).app n).comp ((f.app m).app n),
    (congrArg ((g.app m).app 1) (f.app m).map_one).trans (g.app m).map_one,
    fun e c => (congrArg ((g.app m).app _) ((f.app m).map_relabel e c)).trans
      ((g.app m).map_relabel e _),
    fun js c d => (congrArg ((g.app m).app _) ((f.app m).map_comp js c d)).trans
      ((g.app m).map_comp js _ _)⟩, fun θ n x =>
    (congrArg ((g.app _).app n) (f.naturality θ n x)).trans (g.naturality θ n _)⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- The map `f[n] : A[n] → B[n]` of simplicial sets of `n`-ary operations.
See more: Rezk, Notes on the Hopkins–Miller theorem, §22.2, unnumbered.
Catalogue: ht-con-model-category-structure-on-simplicial-operads. -/
def Hom.arity {A B : SimplicialOperad.{u}} (f : Hom A B) (n : ℕ) : A.arity n ⟶ B.arity n where
  app m := TypeCat.ofHom ((f.app m).app n)
  naturality _ _ θ := by ext x; exact f.naturality θ n x

/-- Weak equivalences of simplicial operads: each `f[n]` is a weak equivalence of simplicial sets
(its geometric realization is a weak homotopy equivalence, `ContinuousMap.IsWeakHomotopyEquiv`).
See more: Rezk, Notes on the Hopkins–Miller theorem, §22.2, unnumbered.
Catalogue: ht-con-model-category-structure-on-simplicial-operads. -/
instance : CategoryWithWeakEquivalences SimplicialOperad.{u} where
  weakEquivalences _ _ f := ∀ n, (SSet.toTop.map (Hom.arity f n)).hom.IsWeakHomotopyEquiv

/-- `X_m ⊆ B_m` is a discrete `Σ`-free `Σ`-object in each degree, closed under degeneracies.
See more: Rezk, Notes on the Hopkins–Miller theorem, §22.2, unnumbered.
Catalogue: ht-con-model-category-structure-on-simplicial-operads. -/
def IsFreeGenerators (X : ∀ m k, Set ((A.level m).ops k)) : Prop :=
  (∀ m k (σ : Equiv.Perm (Fin k)) x, x ∈ X m k →
    (A.level m).relabel σ x ∈ X m k ∧ ((A.level m).relabel σ x = x → σ = 1)) ∧
  ∀ {p q : SimplexCategory} (θ : q ⟶ p), Epi θ → ∀ k x, x ∈ X (op p) k →
    (A.map θ.op).app k x ∈ X (op q) k

/-- A *free map* `f : A → B`: free generators `X ⊆ B` with `B_m ≅ A_m ⊔ F(X_m)` in operads, i.e.
operad maps `B_m → D` are exactly pairs (operad map `A_m → D`, `Σ`-map `X_m → D`).
See more: Rezk, Notes on the Hopkins–Miller theorem, §22.2, unnumbered.
Catalogue: ht-con-model-category-structure-on-simplicial-operads. -/
def Hom.IsFree {A B : SimplicialOperad.{u}} (f : Hom A B) : Prop :=
  ∃ X, B.IsFreeGenerators X ∧ ∀ m (D : UnreducedOperad.{u}) (g : (A.level m).Hom D)
    (h : ∀ k, X m k → D.ops k), (∀ k (σ : Equiv.Perm (Fin k)) (x y : X m k),
      y.1 = (B.level m).relabel σ x → h k y = D.relabel σ (h k x)) →
    ∃! φ : (B.level m).Hom D, (∀ k a, φ.app k ((f.app m).app k a) = g.app k a) ∧
      ∀ k (x : X m k), φ.app k x = h k x

/-- Cofibrations of simplicial operads: retracts of free maps.
See more: Rezk, Notes on the Hopkins–Miller theorem, §22.2, unnumbered.
Catalogue: ht-con-model-category-structure-on-simplicial-operads. -/
instance : CategoryWithCofibrations SimplicialOperad.{u} where
  cofibrations := MorphismProperty.retracts fun _ _ f => Hom.IsFree f

/-- The fibrations of simplicial operads: the maps with the right lifting property against all
trivial cofibrations.
See more: Rezk, Notes on the Hopkins–Miller theorem, §22.2, unnumbered.
Catalogue: ht-con-model-category-structure-on-simplicial-operads. -/
instance : CategoryWithFibrations SimplicialOperad.{u} where
  fibrations := (trivialCofibrations SimplicialOperad.{u}).rlp

/-- The singular `m`-simplices `|Δ[m]| → 𝒜(n)` of `𝒜(n)`, as a discrete space.
See more: Rezk, Notes on the Hopkins–Miller theorem, §22.3, unnumbered.
Catalogue: ht-con-construction-of-a-cofibrant-a-operad-c-over-the-linear-isome. -/
def SingOps (𝒜 : UnreducedOperad.{u}) (m : SimplexCategoryᵒᵖ) (n : ℕ) : Type u :=
  C(SimplexCategory.toTop.{u}.obj m.unop, 𝒜.ops n)

/-- Singular simplices carry the discrete topology.
See more: Rezk, Notes on the Hopkins–Miller theorem, §22.3, unnumbered.
Catalogue: ht-con-construction-of-a-cofibrant-a-operad-c-over-the-linear-isome. -/
instance (𝒜 : UnreducedOperad.{u}) (m : SimplexCategoryᵒᵖ) (n : ℕ) :
    TopologicalSpace (SingOps 𝒜 m n) := ⊥

/-- The topology on singular simplices is discrete.
See more: Rezk, Notes on the Hopkins–Miller theorem, §22.3, unnumbered.
Catalogue: ht-con-construction-of-a-cofibrant-a-operad-c-over-the-linear-isome. -/
instance (𝒜 : UnreducedOperad.{u}) (m : SimplexCategoryᵒᵖ) (n : ℕ) :
    DiscreteTopology (SingOps 𝒜 m n) := ⟨rfl⟩

/-- A singular simplex is applied as a function on `|Δ[m]|`.
See more: Rezk, Notes on the Hopkins–Miller theorem, §22.3, unnumbered.
Catalogue: ht-con-construction-of-a-cofibrant-a-operad-c-over-the-linear-isome. -/
instance (𝒜 : UnreducedOperad.{u}) (m : SimplexCategoryᵒᵖ) (n : ℕ) :
    FunLike (SingOps 𝒜 m n) (SimplexCategory.toTop.{u}.obj m.unop) (𝒜.ops n) :=
  inferInstanceAs (FunLike C(_, _) _ _)

/-- The discrete operad `(Sing 𝒜)_m` of singular `m`-simplices of `𝒜`: unit, relabelling and
composition pointwise (`Sing` preserves products).
See more: Rezk, Notes on the Hopkins–Miller theorem, §22.3, unnumbered.
Catalogue: ht-con-construction-of-a-cofibrant-a-operad-c-over-the-linear-isome. -/
noncomputable def singLevel (𝒜 : UnreducedOperad.{u}) (m : SimplexCategoryᵒᵖ) :
    UnreducedOperad.{u} where
  ops := SingOps 𝒜 m
  one := ContinuousMap.const _ 𝒜.one
  relabel e x := ⟨fun t => 𝒜.relabel e (x t),
    (𝒜.continuous_relabel e).comp (ContinuousMap.continuous (x : C(_, _)))⟩
  comp js x y := ⟨fun t => 𝒜.comp js (x t) fun i => y i t,
    (𝒜.continuous_comp js).comp ((ContinuousMap.continuous (x : C(_, _))).prodMk
      (continuous_pi fun i => ContinuousMap.continuous (y i : C(_, _))))⟩
  continuous_relabel _ := continuous_of_discreteTopology
  continuous_comp _ := continuous_of_discreteTopology
  relabel_refl x := ContinuousMap.ext fun t => 𝒜.relabel_refl (x t)
  relabel_trans e f x := ContinuousMap.ext fun t => 𝒜.relabel_trans e f (x t)
  one_comp x := ContinuousMap.ext fun t => 𝒜.one_comp (x t)
  comp_one x := ContinuousMap.ext fun t => 𝒜.comp_one (x t)
  comp_assoc js ls x y z := ContinuousMap.ext fun t =>
    𝒜.comp_assoc js ls (x t) (fun i => y i t) fun l => z l t
  comp_relabel_left e js x y := ContinuousMap.ext fun t =>
    𝒜.comp_relabel_left e js (x t) fun i => y i t
  comp_relabel_right js js' τ x y := ContinuousMap.ext fun t =>
    𝒜.comp_relabel_right js js' τ (x t) fun i => y i t

/-- The operation spaces of `(Sing 𝒜)_m` are discrete.
See more: Rezk, Notes on the Hopkins–Miller theorem, §22.3, unnumbered.
Catalogue: ht-con-construction-of-a-cofibrant-a-operad-c-over-the-linear-isome. -/
instance (𝒜 : UnreducedOperad.{u}) (m : SimplexCategoryᵒᵖ) (n : ℕ) :
    DiscreteTopology ((singLevel 𝒜 m).ops n) :=
  inferInstanceAs (DiscreteTopology (SingOps 𝒜 m n))

/-- The *singular simplicial operad* `Sing 𝒜` of an operad `𝒜` in `Top`: levels `(Sing 𝒜)_m`,
`θ^*` precomposition with `|θ| : |Δ[m']| → |Δ[m]|`; `(Sing 𝒜)[n]` is `Sing 𝒜(n)`.
See more: Rezk, Notes on the Hopkins–Miller theorem, §22.3, unnumbered.
Catalogue: ht-con-construction-of-a-cofibrant-a-operad-c-over-the-linear-isome. -/
noncomputable def sing (𝒜 : UnreducedOperad.{u}) : SimplicialOperad.{u} where
  level := singLevel 𝒜
  discrete _ _ := inferInstance
  map θ := ⟨fun n => ⟨fun x => (x : C(_, _)).comp (SimplexCategory.toTop.map θ.unop).hom,
    continuous_of_discreteTopology⟩, rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩
  map_id m n x := by
    refine ContinuousMap.ext fun t => ?_
    change (show C(_, 𝒜.ops n) from x) ((SimplexCategory.toTop.map (𝟙 m.unop)).hom t) =
      (show C(_, 𝒜.ops n) from x) t
    rw [CategoryTheory.Functor.map_id]; rfl
  map_comp f g n x := by
    refine ContinuousMap.ext fun t => ?_
    change (show C(_, 𝒜.ops n) from x) ((SimplexCategory.toTop.map (g.unop ≫ f.unop)).hom t) =
      (show C(_, 𝒜.ops n) from x) ((SimplexCategory.toTop.map f.unop).hom
        ((SimplexCategory.toTop.map g.unop).hom t))
    rw [CategoryTheory.Functor.map_comp]; rfl

/-- `(Sing 𝒜)[n]` is Mathlib's singular simplicial set `TopCat.toSSet` of `𝒜(n)`.
See more: Rezk, Notes on the Hopkins–Miller theorem, §22.3, unnumbered.
Catalogue: ht-con-construction-of-a-cofibrant-a-operad-c-over-the-linear-isome. -/
noncomputable def singArity (𝒜 : UnreducedOperad.{u}) (n : ℕ) :
    (sing 𝒜).arity n ⟶ TopCat.toSSet.obj (TopCat.of (𝒜.ops n)) where
  app _ := TypeCat.ofHom fun x => ULift.up (TopCat.ofHom (show C(_, _) from x))
  naturality _ _ _ := rfl

/-- The simplicial set `A[k] × A[j₁] × ⋯ × A[jₖ]` (products levelwise), the source of the
composition of a simplicial operad.
See more: Rezk, Notes on the Hopkins–Miller theorem, §22.2, unnumbered.
Catalogue: ht-con-construction-of-a-cofibrant-a-operad-c-over-the-linear-isome. -/
def compSource {k : ℕ} (js : Fin k → ℕ) : SSet.{u} where
  obj m := (A.level m).ops k × ∀ i, (A.level m).ops (js i)
  map f := TypeCat.ofHom fun p => ((A.map f).app k p.1, fun i => (A.map f).app (js i) (p.2 i))
  map_id m := by
    ext p
    · exact A.map_id m k p.1
    · exact A.map_id m _ _
  map_comp f g := by
    ext p
    · exact A.map_comp f g k p.1
    · exact A.map_comp f g _ _

/-- The projection `A[k] × A[j₁] × ⋯ × A[jₖ] → A[k]`.
See more: Rezk, Notes on the Hopkins–Miller theorem, §22.2, unnumbered.
Catalogue: ht-con-construction-of-a-cofibrant-a-operad-c-over-the-linear-isome. -/
def compFst {k : ℕ} (js : Fin k → ℕ) : A.compSource js ⟶ A.arity k where
  app _ := TypeCat.ofHom Prod.fst
  naturality _ _ _ := rfl

/-- The projection `A[k] × A[j₁] × ⋯ × A[jₖ] → A[jᵢ]`.
See more: Rezk, Notes on the Hopkins–Miller theorem, §22.2, unnumbered.
Catalogue: ht-con-construction-of-a-cofibrant-a-operad-c-over-the-linear-isome. -/
def compSnd {k : ℕ} (js : Fin k → ℕ) (i : Fin k) : A.compSource js ⟶ A.arity (js i) where
  app _ := TypeCat.ofHom fun p => p.2 i
  naturality _ _ _ := rfl

/-- The composition `A[k] × A[j₁] × ⋯ × A[jₖ] → A[j₁ + ⋯ + jₖ]` of a simplicial operad.
See more: Rezk, Notes on the Hopkins–Miller theorem, §22.2, unnumbered.
Catalogue: ht-con-construction-of-a-cofibrant-a-operad-c-over-the-linear-isome. -/
def compArity {k : ℕ} (js : Fin k → ℕ) : A.compSource js ⟶ A.arity (∑ i, js i) where
  app m := TypeCat.ofHom fun p => (A.level m).comp js p.1 p.2
  naturality _ _ f := by ext p; exact ((A.map f).map_comp js p.1 p.2).symm

end SimplicialOperad
