import Canon.Geometry.Manifold.Bordism.Haloed.Sanity
import Canon.Geometry.Manifold.Bordism.Structured.Witnesses.Flat
import Canon.Lemmas.Manifold.InclusionSite

/-!
# Structures on empty manifolds

On the empty manifold there is one flat bundle, and one map to the empty space. For such structures
all identifications on an empty manifold agree.
-/

open Set Topology Manifold CategoryTheory TopologicalSpace Opposite SmoothManifoldCat
open SmoothManifoldCat.CoorientedHalation HaloedBordism.EmptyBordism ManifoldWithInclusions
open AdditionalLemmas.FlatBundle (void fromVoid hom_void_ext bundles trivial voidIso iso_ext)
open scoped ContDiff

universe v u

noncomputable section

namespace AdditionalLemmas.EmptyManifold

/-- Every set is a neighbourhood of the image of an empty space. -/
theorem mem_nhdsSet_range {X P : Type} [TopologicalSpace P] [IsEmpty X] (e : X → P) (s : Set P) :
    s ∈ 𝓝ˢ (range e) := by
  rw [range_eq_empty, nhdsSet_empty]
  exact Filter.mem_bot

/-- Near an empty set all chains of germs agree. -/
theorem exists_mem_nhdsSet_range {X P : Type} [TopologicalSpace P] [IsEmpty X] (e : X → P)
    (p : P → Prop) : ∃ O ∈ 𝓝ˢ (range e), ∀ y ∈ O, p y :=
  ⟨∅, mem_nhdsSet_range _ _, fun _ h => h.elim⟩

/-- Two empty manifolds are diffeomorphic. -/
def diffeo (X Y : SmoothManifoldCat) [IsEmpty X.M] [IsEmpty Y.M] : Diffeomorph X.I Y.I X.M Y.M ∞ :=
  ⟨⟨isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim⟩, isEmptyElim, isEmptyElim⟩

/-- The map of halations out of an empty manifold. -/
def haloHom {X Y : SmoothManifoldCat} [IsEmpty X.M] {n : ℕ} (hX : X.HaloPair n) (hY : Y.HaloPair n)
    (φ : X.M → Y.M) : hX.Hom hY φ :=
  ⟨emptyGerm _ _ _, emptyGerm _ _ _, fun _ _ h _ _ => h.elim⟩

/-- On an empty manifold all squares of maps of haloed manifolds commute. -/
theorem commutes {X Y Y' Z : SmoothManifoldCat} [IsEmpty X.M] {n : ℕ}
    {hX : X.HaloPair n} {hY : Y.HaloPair n} {hY' : Y'.HaloPair n} {hZ : Z.HaloPair n}
    {φ : X.M → Y.M} {ψ : Y.M → Z.M} {φ' : X.M → Y'.M} {ψ' : Y'.M → Z.M} (H : hX.Hom hY φ)
    (K : hY.Hom hZ ψ) (H' : hX.Hom hY' φ') (K' : hY'.Hom hZ ψ') : H.Commutes K H' K' :=
  ⟨funext fun x => isEmptyElim x, exists_mem_nhdsSet_range _ _, exists_mem_nhdsSet_range _ _⟩

/-- The vertical germ along an empty manifold. -/
def verticalGerm {n : ℕ} (A : HaloedObject n) [IsEmpty A.X.M] (Y : SmoothManifoldCat)
    (f : A.X.M × unitInterval → Y.M) (R : Set Y.M) (s : ℝ) : A.VerticalGerm Y f R s where
  nbhd := ⊤
  mem_nbhd a := isEmptyElim a
  toEmb := ⟨fun (p : (⊤ : Opens (A.X.M × (ℝ × ℝ)))) => isEmptyElim p.1.1,
    @isSmoothEmbedding_of_isEmpty _ _
      ⟨fun (p : (⊤ : Opens (A.X.M × (ℝ × ℝ)))) => isEmptyElim p.1.1⟩ _,
    fun _ ⟨p, _⟩ => isEmptyElim p.1.1⟩
  apply_zero a := isEmptyElim a
  mem a := isEmptyElim a

variable {d : ℕ}

/-- The empty manifold has one `F`-structure, without automorphisms, as it must for a stack `F`. -/
class OneOnEmpty
    (F : Pseudofunctor (LocallyDiscrete (ManifoldWithInclusions.{0} d)ᵒᵖ) Cat.{v, u}) where
  /-- The structure. -/
  structureOn : F.obj ⟨op (void d)⟩
  /-- Any two structures are isomorphic. -/
  iso (s t : F.obj ⟨op (void d)⟩) : s ≅ t
  iso_ext {s t : F.obj ⟨op (void d)⟩} (f g : s ≅ t) : f = g

/-- The empty manifold has one flat bundle. -/
instance (G : Type) [Group G] : OneOnEmpty (bundles G d) where
  structureOn := trivial G _
  iso := voidIso
  iso_ext _ _ := iso_ext fun x => isEmptyElim x

/-- The structure of a map to the empty space: only the empty manifold has one. -/
abbrev onlyEmpty (d : ℕ) : Pseudofunctor (LocallyDiscrete (ManifoldWithInclusions.{0} d)ᵒᵖ) Cat :=
  (continuousMaps d Empty ⋙ typeToCat.{0}).toPseudofunctor'

/-- The empty manifold has one map to the empty space. -/
instance : OneOnEmpty (onlyEmpty d) where
  structureOn := (⟨ContinuousMap.id Empty⟩ : Discrete C(Empty, Empty))
  iso _ _ := eqToIso (C := Discrete C(Empty, Empty)) (Discrete.ext (ContinuousMap.ext Empty.rec))
  iso_ext f g :=
    have key {a b : Discrete C(Empty, Empty)} (u v : a ⟶ b) : u = v := Subsingleton.elim u v
    Iso.ext (key f.hom g.hom)

variable {F : Pseudofunctor (LocallyDiscrete (ManifoldWithInclusions.{0} d)ᵒᵖ) Cat.{v, u}}
  [OneOnEmpty F] {X₀ X₁ X₂ X₃ : SmoothManifoldCat} [IsEmpty X₀.M]
  {h₀ : X₀.CoorientedHalation d} {h₁ : X₁.CoorientedHalation d}
  {h₂ : X₂.CoorientedHalation d} {h₃ : X₃.CoorientedHalation d}
  {φ₁ : X₀.M → X₁.M} {φ₂ : X₀.M → X₂.M} {ψ₁ : X₁.M → X₃.M} {ψ₂ : X₂.M → X₃.M} {θ : X₀.M → X₃.M}
  {ρ : h₀.FStructure F} {σ₁ : h₁.FStructure F} {σ₂ : h₂.FStructure F} {τ : h₃.FStructure F}

/-- A manifold with a map to the empty space is empty. -/
theorem isEmpty_of_onlyEmpty {X : SmoothManifoldCat} {h : X.CoorientedHalation d}
    (σ : h.FStructure (onlyEmpty d)) : IsEmpty X.M :=
  ⟨fun x => ((σ.s : Discrete C(σ.M, Empty)).as (σ.toFun x)).elim⟩

/-- The structure on an empty manifold. -/
def fStructure (h : X₀.CoorientedHalation d) : h.FStructure F :=
  ⟨void d, OneOnEmpty.structureOn, isEmptyElim, emptyGerm _ _ _⟩

/-- The structure on an empty manifold is the restriction of any other structure. -/
def restriction (g : h₀.Germ h₁.Y (h₁.emb.toFun ∘ φ₁)) : ρ.Restriction σ₁ g where
  U := void d
  i := fromVoid _
  j := fromVoid _
  range_subset := fun _ ⟨x, _⟩ => isEmptyElim x
  germ_comm u := isEmptyElim u
  iso := OneOnEmpty.iso _ _

/-- On an empty manifold all identifications agree. -/
theorem agreeOn {g₁ : h₀.Germ h₁.Y (h₁.emb.toFun ∘ φ₁)}
    {g₂ : h₀.Germ h₂.Y (h₂.emb.toFun ∘ φ₂)} {χ₁ : h₁.Germ h₃.Y (h₃.emb.toFun ∘ ψ₁)}
    {χ₂ : h₂.Germ h₃.Y (h₃.emb.toFun ∘ ψ₂)} (s₁ : ρ.Restriction σ₁ g₁)
    (r₁ : σ₁.Restriction τ χ₁) (s₂ : ρ.Restriction σ₂ g₂) (r₂ : σ₂.Restriction τ χ₂) :
    s₁.AgreeOn r₁ s₂ r₂ :=
  ⟨void d, fromVoid _, fromVoid _, fromVoid _, fromVoid _, hom_void_ext _ _, hom_void_ext _ _,
    hom_void_ext _ _, hom_void_ext _ _, fun _ ⟨x, _⟩ => isEmptyElim x, OneOnEmpty.iso_ext _ _⟩

/-- On an empty manifold every identification is the composite of two others. -/
theorem factors {g₁ : h₀.Germ h₁.Y (h₁.emb.toFun ∘ φ₁)}
    {χ₁ : h₁.Germ h₃.Y (h₃.emb.toFun ∘ ψ₁)} {g : h₀.Germ h₃.Y (h₃.emb.toFun ∘ θ)}
    (s : ρ.Restriction σ₁ g₁) (r : σ₁.Restriction τ χ₁) (t : ρ.Restriction τ g) : s.Factors r t :=
  ⟨void d, fromVoid _, fromVoid _, fromVoid _, hom_void_ext _ _, hom_void_ext _ _,
    hom_void_ext _ _, fun _ ⟨x, _⟩ => isEmptyElim x, OneOnEmpty.iso_ext _ _⟩

end AdditionalLemmas.EmptyManifold
