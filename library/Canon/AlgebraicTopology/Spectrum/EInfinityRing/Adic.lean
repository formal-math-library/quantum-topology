import Canon.AlgebraicGeometry.Spectral.ZariskiSpectrum
import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.Topology.Algebra.Nonarchimedean.AdicTopology
/-!
# Adic `E∞`-rings

Ideals of definition and adic topologies on a commutative ring, modules over an `E∞` ring space with
their homotopy groups and their completeness at an ideal, and adic `E∞`-rings and algebras with the
complete ones among them.
-/

universe u

open scoped Topology

variable {R : Type*} [CommRing R]

/-- An *ideal of definition* of a topology on a commutative ring `R`: a finitely generated ideal
`I ⊆ R` such that the topology is the `I`-adic topology (basis `x + Iⁿ`, `x ∈ R`, `n ≥ 0`).
See more: Lurie, Elliptic Cohomology II, p. 11, prose.
Catalogue: ht-def-i-adic-topology. -/
def IsIdealOfDefinition [TopologicalSpace R] (I : Ideal R) : Prop :=
  I.FG ∧ IsAdic I

variable (R) in
/-- A topology on a commutative ring `R` is *adic* if it is the `I`-adic topology of a finitely
generated ideal `I ⊆ R`, i.e. if `R` has an ideal of definition.
See more: Lurie, Elliptic Cohomology II, p. 11, prose.
Catalogue: ht-def-i-adic-topology. -/
def IsAdicTopology [TopologicalSpace R] : Prop :=
  ∃ I : Ideal R, IsIdealOfDefinition I

namespace EInfinityRingSpace

variable {P : Operad.EInfinityPair.{u}}

/-- The binary addition `(a, b) ↦ θ(c; a, b)` of an `E∞` ring space, `c ∈ C(2)`, as a map.
See more: Lurie, Elliptic Cohomology II, p. 10, prose (Notation and Terminology).
Catalogue: ht-con-module-over-an-e-infinity-ring-module-spectrum. -/
def addMap (A : EInfinityRingSpace P) (c : P.add.ops 2) : C(A.carrier × A.carrier, A.carrier) :=
  ⟨fun p => A.addAct.act c ![p.1, p.2], (A.addAct.continuous_act 2).comp
    (continuous_const.prodMk (continuous_fst.matrixVecCons
      (continuous_snd.matrixVecCons continuous_const)))⟩

/-- The binary multiplication `(a, b) ↦ ξ(c; a, b)` of an `E∞` ring space, `c ∈ G(2)`, as a map.
See more: Lurie, Elliptic Cohomology II, p. 10, prose (Notation and Terminology).
Catalogue: ht-con-module-over-an-e-infinity-ring-module-spectrum. -/
def mulMap (A : EInfinityRingSpace P) (c : P.mul.ops 2) : C(A.carrier × A.carrier, A.carrier) :=
  ⟨fun p => A.mulAct.act c ![p.1, p.2], (A.mulAct.continuous_act 2).comp
    (continuous_const.prodMk (continuous_fst.matrixVecCons
      (continuous_snd.matrixVecCons continuous_const)))⟩

/-- A *homotopy module over the ring space* `A` of an `E∞`-ring, the library's stand-in for an
object of `Mod_A`: a spectrum `M = (Mᵢ ≅ ΩMᵢ₊₁)` with an action `A × Mᵢ → Mᵢ` by maps of
infinite loop sequences and the module laws as homotopies of maps: `y ↦ 1·y` is homotopic to
`id`, `y ↦ 0·y` to the constant map `∗`, `(a, b, y) ↦ ξ(c; a, b)·y` to `(a, b, y) ↦ a·(b·y)`,
and `(a, b, y) ↦ θ(c; a, b)·y` to `(a, b, y) ↦ a·y + b·y` as maps to `ΩMᵢ₊₁` (the sum of
`Mᵢ = ΩMᵢ₊₁` is concatenation of loops). So `1` acts as the identity on every `πₙ(Mᵢ)` (`π₁`
of the loop space `Mᵢ` acts trivially). Only the zeroth space `A = Ω^∞A` acts, additively up to
one homotopy: this is a module over the ring space `A`, wider than an `A`-module spectrum (over
`ofCommRing ℤ` the sphere spectrum is one).
See more: Lurie, Elliptic Cohomology II, p. 10, prose (Notation and Terminology).
See more: Lurie, Elliptic Cohomology I, §Notation and Terminology, p. 6, unnumbered bullet 3.
See more: Lurie, Elliptic Cohomology III, p. 21, prose.
See more: Lurie, A survey of elliptic cohomology, §2.1, unnumbered (prose).
See more: Lurie, Elliptic Cohomology III, p. 13, prose.
Catalogue: ht-con-module-over-an-e-infinity-ring-module-spectrum. -/
structure RingSpaceHomotopyModule (A : EInfinityRingSpace P) where
  /-- The underlying spectrum, an infinite loop sequence `Mᵢ ≅ ΩMᵢ₊₁`. -/
  seq : InfiniteLoopSequence.{u}
  /-- The action `(a, y) ↦ a·y` of `A` on `Mᵢ`. -/
  act : ∀ i, C(A.carrier × seq.space i, seq.space i)
  act_base : ∀ i a, act i (a, seq.base i) = seq.base i
  toLoop_act : ∀ i a y t, seq.toLoop i (act i (a, y)) t = act (i + 1) (a, seq.toLoop i y t)
  act_one : ∀ i, ((act i).comp ((ContinuousMap.const _ A.one).prodMk (.id _))).Homotopic (.id _)
  act_zero : ∀ i, ((act i).comp ((ContinuousMap.const _ A.zero).prodMk (.id _))).Homotopic
    (.const _ (seq.base i))
  act_mul : ∀ i (c : P.mul.ops 2),
    ((act i).comp ⟨fun p : A.carrier × A.carrier × seq.space i =>
        (A.mulMap c (p.1, p.2.1), p.2.2), by fun_prop⟩).Homotopic
      ((act i).comp ((ContinuousMap.id _).prodMap (act i)))
  act_add : ∀ i (c : P.add.ops 2),
    (⟨fun p : A.carrier × A.carrier × seq.space i =>
        seq.toLoop i (act i (A.addMap c (p.1, p.2.1), p.2.2)), by fun_prop⟩ :
      C(_, Path (seq.base (i + 1)) (seq.base (i + 1)))).Homotopic
      ⟨fun p => (seq.toLoop i (act i (p.1, p.2.2))).trans (seq.toLoop i (act i (p.2.1, p.2.2))),
        Continuous.path_trans (by fun_prop) (by fun_prop)⟩

namespace RingSpaceHomotopyModule

variable {A : EInfinityRingSpace P} (M : A.RingSpaceHomotopyModule)

/-- A map of `A`-modules: a map of infinite loop sequences `fᵢ : Mᵢ → Nᵢ` with `fᵢ(a·y) = a·fᵢ(y)`.
See more: Lurie, Elliptic Cohomology II, p. 10, prose (Notation and Terminology).
See more: Lurie, Elliptic Cohomology II, §1.4.1, unnumbered, opening paragraph.
Catalogue: ht-con-module-over-an-e-infinity-ring-module-spectrum. -/
@[ext]
structure Hom (M N : A.RingSpaceHomotopyModule) extends InfiniteLoopSequence.Hom M.seq N.seq where
  map_act : ∀ i a y, app i (M.act i (a, y)) = N.act i (a, app i y)

/-- The identity map of an `A`-module.
See more: Lurie, Elliptic Cohomology II, p. 10, prose (Notation and Terminology).
Catalogue: ht-con-module-over-an-e-infinity-ring-module-spectrum. -/
def Hom.id : M.Hom M :=
  ⟨⟨fun _ => .id _, fun _ => rfl, fun _ _ _ => rfl⟩, fun _ _ _ => rfl⟩

/-- The composite `g ∘ f` of maps of `A`-modules.
See more: Lurie, Elliptic Cohomology II, p. 10, prose (Notation and Terminology).
Catalogue: ht-con-module-over-an-e-infinity-ring-module-spectrum. -/
def Hom.comp {M N L : A.RingSpaceHomotopyModule} (g : N.Hom L) (f : M.Hom N) : M.Hom L :=
  ⟨⟨fun i => (g.app i).comp (f.app i),
    fun i => by simp only [ContinuousMap.comp_apply, f.app_base, g.app_base],
    fun i y t => by simp only [ContinuousMap.comp_apply, f.toLoop_app, g.toLoop_app]⟩,
    fun i a y => by simp only [ContinuousMap.comp_apply, f.map_act, g.map_act]⟩

/-- The category of homotopy modules over the ring space `A`, with `Hom.id` and `Hom.comp`.
See more: Lurie, Elliptic Cohomology II, p. 10, prose (Notation and Terminology).
Catalogue: ht-con-module-over-an-e-infinity-ring-module-spectrum. -/
instance category : CategoryTheory.Category A.RingSpaceHomotopyModule where
  Hom := Hom
  id := Hom.id
  comp f g := Hom.comp g f
  id_comp _ := Hom.ext rfl
  comp_id _ := Hom.ext rfl
  assoc _ _ _ := Hom.ext rfl

/-- The levelwise weak homotopy equivalences `f : M → N`: every `fᵢ : Mᵢ → Nᵢ` is a weak homotopy
equivalence. Localizing at them gives the homotopy category `hMod_A`.
See more: Lurie, Elliptic Cohomology II, p. 10, prose (Notation and Terminology).
Catalogue: ht-con-module-over-an-e-infinity-ring-module-spectrum. -/
def levelwiseWeakEquivalences : CategoryTheory.MorphismProperty A.RingSpaceHomotopyModule :=
  fun M N (f : M.Hom N) => ∀ i, (f.app i).IsWeakHomotopyEquiv

/-- The homotopy group `πₙM`, `n ∈ ℤ`, of an `A`-module: `π_{n+i}(Mᵢ)` at the basepoint for
`i = max(-n, 0) + 2`. Every `i ≥ -n` gives the same group through `Mᵢ ≅ ΩMᵢ₊₁`; the shift by `2`
makes `πₙM` an abelian group (Mathlib's `HomotopyGroup.commGroup`) for every `n`.
See more: Lurie, Elliptic Cohomology II, p. 10, prose (Notation and Terminology).
See more: Lurie, A survey of elliptic cohomology, §2.1, unnumbered (prose).
Catalogue: ht-con-module-over-an-e-infinity-ring-module-spectrum. -/
abbrev homotopyGroup (n : ℤ) : Type u :=
  π_ (n.toNat + 2) (M.seq.space ((-n).toNat + 2)) (M.seq.base ((-n).toNat + 2))

/-- `M` is *discrete* (an *ordinary* `A`-module): `πₙM = 0` for every `n ≠ 0`.
See more: Lurie, Elliptic Cohomology II, p. 10, prose (Notation and Terminology).
Catalogue: ht-con-module-over-an-e-infinity-ring-module-spectrum. -/
def IsDiscrete : Prop :=
  ∀ n : ℤ, n ≠ 0 → Subsingleton (M.homotopyGroup n)

/-- The homotopy limit, at level `i`, of the tower `⋯ → M → M → M` whose maps are multiplication
by `a`: sequences `(yₖ)` in `Mᵢ` with paths `γₖ` from `a·yₖ₊₁` to `yₖ`.
See more: Lurie, Elliptic Cohomology II, p. 12, prose.
See more: Lurie, Elliptic Cohomology III, Definition 1.1.26.
Catalogue: ht-def-i-complete-module-over-an-e-ring. -/
abbrev towerLimit (a : A.carrier) (i : ℕ) : Type u :=
  {p : (ℕ → M.seq.space i) × (ℕ → C(unitInterval, M.seq.space i)) //
    ∀ k, p.2 k 0 = M.act i (a, p.1 (k + 1)) ∧ p.2 k 1 = p.1 k}

/-- `M` is *`(x)`-complete*, `x = [a] ∈ π₀A`: the limit of the tower `⋯ → M → M → M` of
multiplications by `a` vanishes, i.e. is weakly contractible at every level.
See more: Lurie, Elliptic Cohomology II, p. 12, prose.
See more: Lurie, Elliptic Cohomology III, Definition 1.1.26.
Catalogue: ht-def-i-complete-module-over-an-e-ring. -/
def IsCompleteAt (a : A.carrier) : Prop :=
  ∀ i, (ContinuousMap.const (M.towerLimit a i) PUnit.unit.{u + 1}).IsWeakHomotopyEquiv

/-- `M` is *`I`-complete*, `I ⊆ π₀A` an ideal: `M` is `(x)`-complete for every `x ∈ I`.
See more: Lurie, Elliptic Cohomology II, p. 12, prose.
See more: Lurie, Elliptic Cohomology III, Definition 1.1.26.
Catalogue: ht-def-i-complete-module-over-an-e-ring. -/
def IsComplete (R : A.Pi0Ring) (I : Ideal R.ring) : Prop :=
  ∀ x ∈ I, ∀ a : A.carrier, ZerothHomotopy.mk a = R.equiv x → M.IsCompleteAt a

/-- `M` is `A` *regarded as an `A`-module*: `M` is connective, and a based weak homotopy
equivalence `e : A → M₀` (`e 0 = ∗`) intertwines, up to homotopy of maps `A × A → M₀`, the action
`(a, e b) ↦ a·e(b)` with `e ∘ ξ(c; a, b)` for some `c ∈ G(2)`.
See more: Lurie, Elliptic Cohomology II, p. 12, prose.
Catalogue: ht-def-complete-adic-ring. -/
def IsSelf : Prop :=
  ∃ (e : C(A.carrier, M.seq.space 0)) (c : P.mul.ops 2), e.IsWeakHomotopyEquiv ∧
    e A.zero = M.seq.base 0 ∧
    ((M.act 0).comp ((ContinuousMap.id _).prodMap e)).Homotopic (e.comp (A.mulMap c)) ∧
    ∀ i, Subsingleton (ZerothHomotopy (M.seq.space (i + 1)))

end RingSpaceHomotopyModule

/-- The identity map of an `E∞`-ring.
See more: Lurie, Elliptic Cohomology II, Definition 0.0.11.
Catalogue: ht-def-adic-e-ring. -/
def Hom.id (A : EInfinityRingSpace P) : Hom A A where
  toContinuousMap := .id _
  isHom_add _ _ := rfl
  isHom_mul _ _ := rfl

/-- The composite `g ∘ f` of maps of `E∞`-rings.
See more: Lurie, Elliptic Cohomology II, Definition 0.0.11.
Catalogue: ht-def-adic-e-ring. -/
def Hom.comp {A B C : EInfinityRingSpace P} (g : Hom B C) (f : Hom A B) : Hom A C where
  toContinuousMap := g.toContinuousMap.comp f.toContinuousMap
  isHom_add c y := by
    simp only [ContinuousMap.comp_apply, f.isHom_add c y, g.isHom_add]; rfl
  isHom_mul c y := by
    simp only [ContinuousMap.comp_apply, f.isHom_mul c y, g.isHom_mul]; rfl

/-- The ring map `π₀f : π₀A → π₀B` induced by a map `f : A → B` of `E∞`-rings.
See more: Lurie, Elliptic Cohomology II, Definition 0.0.11.
Catalogue: ht-def-adic-e-ring. -/
def Hom.pi0Map {A B : EInfinityRingSpace P} (f : Hom A B) (R : A.Pi0Ring) (S : B.Pi0Ring) :
    R.ring → S.ring := fun x =>
  S.equiv.symm (ZerothHomotopy.lift (ZerothHomotopy.mk ∘ f.toContinuousMap)
    (fun _ _ p => ZerothHomotopy.sound (p.map f.toContinuousMap.continuous)) (R.equiv x))

end EInfinityRingSpace

/-- An *adic `E∞`-ring* `(A, τ)`: an `E∞`-ring `A` and an adic topology `τ` on `π₀A`.
See more: Lurie, Elliptic Cohomology II, Definition 0.0.11.
Catalogue: ht-def-adic-e-ring. -/
structure AdicEInfinityRing (P : Operad.EInfinityPair.{u}) where
  /-- The `E∞`-ring `A`. -/
  ring : EInfinityRingSpace P
  /-- The commutative ring `π₀A`. -/
  pi0 : ring.Pi0Ring
  /-- The topology `τ` on `π₀A`. -/
  [top : TopologicalSpace pi0.ring]
  isAdicTopology : IsAdicTopology pi0.ring

attribute [instance] AdicEInfinityRing.top

namespace AdicEInfinityRing

variable {P : Operad.EInfinityPair.{u}}

/-- The mapping space `Map_{CAlg^ad}(A, A') = Map^cont_CAlg(A, A')`: the maps `f : A → A'` of
`E∞`-rings with `π₀f` continuous, a union of path components of `Map_CAlg(A, A')`.
See more: Lurie, Elliptic Cohomology II, Definition 0.0.11.
Catalogue: ht-def-adic-e-ring. -/
abbrev Hom (A A' : AdicEInfinityRing P) : Type u :=
  {f : EInfinityRingSpace.Hom A.ring A'.ring // Continuous (f.pi0Map A.pi0 A'.pi0)}

/-- The identity map of an adic `E∞`-ring.
See more: Lurie, Elliptic Cohomology II, Definition 0.0.11.
Catalogue: ht-def-adic-e-ring. -/
def Hom.id (A : AdicEInfinityRing P) : A.Hom A :=
  ⟨EInfinityRingSpace.Hom.id A.ring, by
    have h : (EInfinityRingSpace.Hom.id A.ring).pi0Map A.pi0 A.pi0 = _root_.id := by
      funext x
      change A.pi0.equiv.symm (ZerothHomotopy.lift _ _ (A.pi0.equiv x)) = x
      conv_rhs => rw [← A.pi0.equiv.symm_apply_apply x]
      congr 1
      generalize A.pi0.equiv x = q
      induction q
      rfl
    rw [h]; exact continuous_id_of_le le_rfl⟩

/-- The composite `g ∘ f` of maps of adic `E∞`-rings, over the composite in `CAlg`.
See more: Lurie, Elliptic Cohomology II, Definition 0.0.11.
Catalogue: ht-def-adic-e-ring. -/
def Hom.comp {A B C : AdicEInfinityRing P} (g : B.Hom C) (f : A.Hom B) : A.Hom C :=
  ⟨g.1.comp f.1, by
    have h : (g.1.comp f.1).pi0Map A.pi0 C.pi0 =
        g.1.pi0Map B.pi0 C.pi0 ∘ f.1.pi0Map A.pi0 B.pi0 := by
      funext x
      simp only [EInfinityRingSpace.Hom.pi0Map, Function.comp_apply, Equiv.apply_symm_apply]
      generalize A.pi0.equiv x = q
      induction q
      rfl
    rw [h]
    exact (fun {X Y Z : Type _} {_ : TopologicalSpace X} {_ : TopologicalSpace Y}
      {_ : TopologicalSpace Z} {φ : Y → Z} {ψ : X → Y} (hφ : Continuous φ)
      (hψ : Continuous ψ) => hφ.comp hψ) g.2 f.2⟩

/-- An adic `E∞`-ring `A` is *complete* if `A`, regarded as a module over itself, is `I`-complete
for an ideal of definition `I ⊆ π₀A`.
See more: Lurie, Elliptic Cohomology II, p. 12, prose.
Catalogue: ht-def-complete-adic-ring. -/
def IsComplete (A : AdicEInfinityRing P) : Prop :=
  ∃ I : Ideal A.pi0.ring, IsIdealOfDefinition I ∧
    ∃ M : A.ring.RingSpaceHomotopyModule, M.IsSelf ∧ M.IsComplete A.pi0 I

end AdicEInfinityRing

/-- An object of `CAlg_R^ad = CAlg_R ×_CAlg CAlg^ad`: an adic `E∞`-ring `A` with a map `R → A`
of `E∞`-rings exhibiting `A` as an `E∞`-algebra over `R`.
See more: Lurie, Elliptic Cohomology II, §1.4, unnumbered, opening paragraph.
Catalogue: ht-con-category-of-adic-e-algebras-over-a-base. -/
structure AdicEInfinityAlgebra {P : Operad.EInfinityPair.{u}} (R : EInfinityRingSpace P)
    extends AdicEInfinityRing P where
  /-- The structure map `R → A`. -/
  unit : EInfinityRingSpace.Hom R ring

namespace AdicEInfinityAlgebra

variable {P : Operad.EInfinityPair.{u}} {R : EInfinityRingSpace P}

/-- A map of `CAlg_R^ad`, the `∞`-categorical pullback: a map of adic `E∞`-rings `f : A → A'`
with a path `f ∘ η ⇝ η'` in the mapping space `Map_CAlg(R, A')`.
See more: Lurie, Elliptic Cohomology II, §1.4, unnumbered, opening paragraph.
Catalogue: ht-con-category-of-adic-e-algebras-over-a-base. -/
structure Hom (A A' : AdicEInfinityAlgebra R) where
  /-- The map of adic `E∞`-rings, the projection to `CAlg^ad`. -/
  toAdicHom : A.toAdicEInfinityRing.Hom A'.toAdicEInfinityRing
  /-- The path `f ∘ η ⇝ η'` in `Map_CAlg(R, A')`. -/
  path : Path (toAdicHom.1.comp A.unit) A'.unit

/-- The mapping space `Map_{CAlg_R^ad}(A, A')`: the subspace topology from
`Map_{CAlg^ad}(A, A') × C([0, 1], Map_CAlg(R, A'))`.
See more: Lurie, Elliptic Cohomology II, §1.4, unnumbered, opening paragraph.
Catalogue: ht-con-category-of-adic-e-algebras-over-a-base. -/
instance Hom.instTopologicalSpace (A A' : AdicEInfinityAlgebra R) : TopologicalSpace (A.Hom A') :=
  .induced (fun f => (f.toAdicHom, f.path.toContinuousMap)) inferInstance

/-- The identity map of an adic `E∞`-algebra over `R`, with the constant path.
See more: Lurie, Elliptic Cohomology II, §1.4, unnumbered, opening paragraph.
Catalogue: ht-con-category-of-adic-e-algebras-over-a-base. -/
def Hom.id (A : AdicEInfinityAlgebra R) : A.Hom A :=
  ⟨AdicEInfinityRing.Hom.id _, Path.refl A.unit⟩

/-- The composite `g ∘ f` of maps over `R`, with the path `g ∘ f ∘ η ⇝ g ∘ η' ⇝ η''`.
See more: Lurie, Elliptic Cohomology II, §1.4, unnumbered, opening paragraph.
Catalogue: ht-con-category-of-adic-e-algebras-over-a-base. -/
noncomputable def Hom.comp {A A' A'' : AdicEInfinityAlgebra R} (g : A'.Hom A'') (f : A.Hom A') :
    A.Hom A'' :=
  ⟨g.toAdicHom.comp f.toAdicHom,
    (f.path.map (f := fun h => g.toAdicHom.1.comp h) (continuous_induced_rng.2
      ((ContinuousMap.continuous_postcomp _).comp continuous_induced_dom))).trans g.path⟩

/-- The projection `CAlg_R^ad → CAlg_R` on objects: the `E∞`-ring `A` under `R`.
See more: Lurie, Elliptic Cohomology II, §1.4, unnumbered, opening paragraph.
Catalogue: ht-con-category-of-adic-e-algebras-over-a-base. -/
def toUnder (A : AdicEInfinityAlgebra R) : Σ B : EInfinityRingSpace P, EInfinityRingSpace.Hom R B :=
  ⟨A.ring, A.unit⟩

/-- The projection `CAlg_R^ad → CAlg_R` on maps: the map of `E∞`-rings with its path over `R`.
See more: Lurie, Elliptic Cohomology II, §1.4, unnumbered, opening paragraph.
Catalogue: ht-con-category-of-adic-e-algebras-over-a-base. -/
def Hom.toUnder {A A' : AdicEInfinityAlgebra R} (f : A.Hom A') :
    Σ g : EInfinityRingSpace.Hom A.ring A'.ring, Path (g.comp A.unit) A'.unit :=
  ⟨f.toAdicHom.1, f.path⟩

end AdicEInfinityAlgebra
