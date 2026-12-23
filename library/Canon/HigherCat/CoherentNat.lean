import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve

/-!
# Homotopy coherent natural transformations

For a small category `D` and diagrams `F G : D ⥤ SSet`, a homotopy coherent natural transformation
from `F` to `G` is a family of maps `F(d₀) × Δ[n] ⟶ G(dₙ)`, one for every chain
`d₀ ⟶ d₁ ⟶ ⋯ ⟶ dₙ` of composable arrows of `D`, compatible with the simplicial operators of the
nerve of `D`.  These are the vertices of a simplicial set `HigherCat.coherentNat F G`, the
totalisation of the cosimplicial cobar construction; it is isomorphic to the simplicial set of
strict natural transformations out of the bar resolution of `F`.  When every `G(d)` is a Kan
complex it is a model of the derived mapping space from `F` to `G` for levelwise weak
equivalences.
-/

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

universe u

namespace HigherCat

variable {D : Type} [SmallCategory D]

/-- A family of maps `F(d₀) × Δ[n] × K ⟶ G(dₙ)` of simplicial sets, one for each chain
`σ = (d₀ ⟶ ⋯ ⟶ dₙ)` of composable arrows of `D`; `K` is a simplicial set of parameters. -/
abbrev CoherentFamily (F G : D ⥤ SSet.{u}) (K : SSet.{u}) : Type u :=
  ∀ (n : ℕ) (σ : ComposableArrows D n), F.obj σ.left ⊗ Δ[n] ⊗ K ⟶ G.obj σ.right

/-- A family is coherent when it is compatible with every simplicial operator `θ : [k] ⟶ [n]`:
for a chain `σ` of length `n`, restricting the map of `σ` along `θ` on the simplex coordinate is
the map of the chain `θ^* σ`, preceded by `F(d₀ ⟶ d_{θ 0})` and followed by `G(d_{θ k} ⟶ dₙ)`. -/
def CoherentFamily.IsCoherent {F G : D ⥤ SSet.{u}} {K : SSet.{u}} (φ : CoherentFamily F G K) :
    Prop :=
  ∀ (k n : ℕ) (θ : ⦋k⦌ ⟶ ⦋n⦌) (σ : ComposableArrows D n),
    F.map (σ.map (homOfLE (Fin.zero_le (θ.toOrderHom 0)))) ▷ (Δ[k] ⊗ K) ≫
        φ k ((nerve D).map θ.op σ) ≫
          G.map (σ.map (homOfLE (Fin.le_last (θ.toOrderHom (Fin.last k))))) =
      F.obj σ.left ◁ (SSet.stdSimplex.map θ ▷ K) ≫ φ n σ

/-- Reparametrisation of a family along a map of parameter objects. -/
def CoherentFamily.comap {F G : D ⥤ SSet.{u}} {K K' : SSet.{u}} (κ : K' ⟶ K)
    (φ : CoherentFamily F G K) : CoherentFamily F G K' :=
  fun n σ => F.obj σ.left ◁ (Δ[n] ◁ κ) ≫ φ n σ

/-- Precomposition of a family with a natural transformation of the source diagrams. -/
def CoherentFamily.precomp {F F' G : D ⥤ SSet.{u}} {K : SSet.{u}} (α : F' ⟶ F)
    (φ : CoherentFamily F G K) : CoherentFamily F' G K :=
  fun n σ => α.app σ.left ▷ (Δ[n] ⊗ K) ≫ φ n σ

/-- Postcomposition of a family with a natural transformation of the target diagrams. -/
def CoherentFamily.postcomp {F G G' : D ⥤ SSet.{u}} {K : SSet.{u}} (β : G ⟶ G')
    (φ : CoherentFamily F G K) : CoherentFamily F G' K :=
  fun n σ => φ n σ ≫ β.app σ.right

/-- The family of a natural transformation `α`: on the chain `σ = (d₀ ⟶ ⋯ ⟶ dₙ)` it forgets the
simplex and parameter coordinates and applies `F(d₀ ⟶ dₙ)` followed by `α` at `dₙ`. -/
def CoherentFamily.ofNatTrans {F G : D ⥤ SSet.{u}} (α : F ⟶ G) (K : SSet.{u}) :
    CoherentFamily F G K :=
  fun n σ => fst (F.obj σ.left) (Δ[n] ⊗ K) ≫ F.map σ.hom ≫ α.app σ.right

/-- The value of a family at an object `d` of `D` and a vertex `x` of `F(d)`: the map of the
chain of length zero at `d`, restricted to `x` and to the unique vertex of `Δ[0]`. -/
def CoherentFamily.evalAt {F G : D ⥤ SSet.{u}} {K : SSet.{u}} (d : D) (x : F.obj d _⦋0⦌)
    (φ : CoherentFamily F G K) : K ⟶ G.obj d :=
  lift (SSet.const x) (lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 K)) ≫
    φ 0 (ComposableArrows.mk₀ d)

set_option backward.isDefEq.respectTransparency false in
theorem CoherentFamily.IsCoherent.comap {F G : D ⥤ SSet.{u}} {K K' : SSet.{u}} (κ : K' ⟶ K)
    {φ : CoherentFamily F G K} (h : φ.IsCoherent) : (φ.comap κ).IsCoherent := by
  intro k n θ σ
  have := h k n θ σ
  simp only [CoherentFamily.comap, Category.assoc]
  erw [← whisker_exchange_assoc]
  rw [this]
  simp only [← Category.assoc, ← MonoidalCategory.whiskerLeft_comp]
  congr 2

set_option backward.isDefEq.respectTransparency false in
theorem CoherentFamily.IsCoherent.precomp {F F' G : D ⥤ SSet.{u}} {K : SSet.{u}} (α : F' ⟶ F)
    {φ : CoherentFamily F G K} (h : φ.IsCoherent) : (φ.precomp α).IsCoherent := by
  intro k n θ σ
  have := h k n θ σ
  simp only [CoherentFamily.precomp, Category.assoc]
  erw [← MonoidalCategory.comp_whiskerRight_assoc, α.naturality,
    MonoidalCategory.comp_whiskerRight_assoc]
  rw [this, whisker_exchange_assoc]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem CoherentFamily.IsCoherent.postcomp {F G G' : D ⥤ SSet.{u}} {K : SSet.{u}} (β : G ⟶ G')
    {φ : CoherentFamily F G K} (h : φ.IsCoherent) : (φ.postcomp β).IsCoherent := by
  intro k n θ σ
  have := h k n θ σ
  simp only [CoherentFamily.postcomp, Category.assoc]
  erw [← β.naturality]
  rw [← Category.assoc, ← Category.assoc, ← Category.assoc]
  rw [Category.assoc (F.map _ ▷ _), this]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem CoherentFamily.ofNatTrans_isCoherent {F G : D ⥤ SSet.{u}} (α : F ⟶ G)
    (K : SSet.{u}) : (CoherentFamily.ofNatTrans α K).IsCoherent := by
  intro k n θ σ
  simp only [CoherentFamily.ofNatTrans, Category.assoc]
  erw [whiskerRight_fst_assoc, whiskerLeft_fst_assoc]
  congr 1
  erw [← α.naturality, ← F.map_comp_assoc, ← F.map_comp_assoc, ← σ.map_comp, ← σ.map_comp]
  rfl

theorem CoherentFamily.comap_id {F G : D ⥤ SSet.{u}} {K : SSet.{u}}
    (φ : CoherentFamily F G K) : φ.comap (𝟙 K) = φ := by
  funext n σ
  simp [CoherentFamily.comap]

theorem CoherentFamily.comap_comp {F G : D ⥤ SSet.{u}} {K K' K'' : SSet.{u}} (κ : K' ⟶ K)
    (κ' : K'' ⟶ K') (φ : CoherentFamily F G K) :
    φ.comap (κ' ≫ κ) = (φ.comap κ).comap κ' := by
  funext n σ
  simp [CoherentFamily.comap]

theorem CoherentFamily.precomp_comap {F F' G : D ⥤ SSet.{u}} {K K' : SSet.{u}} (α : F' ⟶ F)
    (κ : K' ⟶ K) (φ : CoherentFamily F G K) :
    (φ.comap κ).precomp α = (φ.precomp α).comap κ := by
  funext n σ
  simp only [CoherentFamily.comap, CoherentFamily.precomp]
  rw [whisker_exchange_assoc]

theorem CoherentFamily.postcomp_comap {F G G' : D ⥤ SSet.{u}} {K K' : SSet.{u}} (β : G ⟶ G')
    (κ : K' ⟶ K) (φ : CoherentFamily F G K) :
    (φ.comap κ).postcomp β = (φ.postcomp β).comap κ := by
  funext n σ
  simp only [CoherentFamily.comap, CoherentFamily.postcomp, Category.assoc]

set_option backward.isDefEq.respectTransparency false in
theorem CoherentFamily.evalAt_comap {F G : D ⥤ SSet.{u}} {K K' : SSet.{u}}
    (d : D) (x : F.obj d _⦋0⦌) (κ : K' ⟶ K) (φ : CoherentFamily F G K) :
    (φ.comap κ).evalAt d x = κ ≫ φ.evalAt d x := by
  simp only [CoherentFamily.evalAt, CoherentFamily.comap, ← Category.assoc]
  congr 1

/-- The simplicial set of homotopy coherent natural transformations from `F` to `G`: its
`m`-simplices are the coherent families with parameter object `Δ[m]`, and simplicial operators
act by reparametrisation.

Original citation: Riehl (2014), Categorical homotopy theory, p.109.
See more: Shulman, Homotopy limits and colimits and enriched homotopy theory, arXiv:math/0610194,
Definition 10.2, Lemma 19.7; Loregian, Coend calculus, arXiv:1501.02503, Definition 7.2.17
Original citation: Riehl (2014), Categorical homotopy theory, p.65.
See more: Shulman, Homotopy limits and colimits and enriched homotopy theory, arXiv:math/0610194,
Definitions 19.5 and 19.6
Convention: defined for all diagrams; it computes the derived mapping space when every G(d) is a Kan complex. -/
def coherentNat (F G : D ⥤ SSet.{u}) : SSet.{u} where
  obj Δ := {φ : CoherentFamily F G (SSet.stdSimplex.obj Δ.unop) // φ.IsCoherent}
  map f := ↾fun φ => ⟨φ.1.comap (SSet.stdSimplex.map f.unop), φ.2.comap _⟩
  map_id Δ := by
    refine ConcreteCategory.hom_ext _ _ fun φ => Subtype.ext ?_
    exact (congrArg (fun κ => φ.1.comap κ) (SSet.stdSimplex.map_id _)).trans φ.1.comap_id
  map_comp f g := by
    refine ConcreteCategory.hom_ext _ _ fun φ => Subtype.ext ?_
    exact (congrArg (fun κ => φ.1.comap κ) (SSet.stdSimplex.map_comp _ _)).trans
      (φ.1.comap_comp _ _)

/-- Precomposition with a natural transformation of source diagrams. -/
def coherentNat.precomp {F F' : D ⥤ SSet.{u}} (α : F' ⟶ F) (G : D ⥤ SSet.{u}) :
    coherentNat F G ⟶ coherentNat F' G where
  app Δ := ↾fun φ => ⟨φ.1.precomp α, φ.2.precomp α⟩
  naturality Δ Δ' f := by
    refine ConcreteCategory.hom_ext _ _ fun φ => Subtype.ext ?_
    exact CoherentFamily.precomp_comap α _ φ.1

/-- Postcomposition with a natural transformation of target diagrams. -/
def coherentNat.postcomp (F : D ⥤ SSet.{u}) {G G' : D ⥤ SSet.{u}} (β : G ⟶ G') :
    coherentNat F G ⟶ coherentNat F G' where
  app Δ := ↾fun φ => ⟨φ.1.postcomp β, φ.2.postcomp β⟩
  naturality Δ Δ' f := by
    refine ConcreteCategory.hom_ext _ _ fun φ => Subtype.ext ?_
    exact CoherentFamily.postcomp_comap β _ φ.1

/-- The vertex of `coherentNat F G` given by a natural transformation `F ⟶ G`. -/
def coherentNat.ofNatTrans {F G : D ⥤ SSet.{u}} (α : F ⟶ G) : coherentNat F G _⦋0⦌ :=
  ⟨CoherentFamily.ofNatTrans α _, CoherentFamily.ofNatTrans_isCoherent α _⟩

/-- Evaluation of homotopy coherent natural transformations at an object `d` of `D` and a
vertex `x` of `F(d)`, as a map of simplicial sets to `G(d)`. -/
def coherentNat.evalAt {F G : D ⥤ SSet.{u}} (d : D) (x : F.obj d _⦋0⦌) :
    coherentNat F G ⟶ G.obj d where
  app Δ := ↾fun φ => SSet.yonedaEquiv (φ.1.evalAt d x)
  naturality Δ Δ' f := by
    refine ConcreteCategory.hom_ext _ _ fun φ => ?_
    exact (congrArg SSet.yonedaEquiv (φ.1.evalAt_comap d x _)).trans
      (SSet.yonedaEquiv_naturality f.unop (φ.1.evalAt d x)).symm

end HigherCat
