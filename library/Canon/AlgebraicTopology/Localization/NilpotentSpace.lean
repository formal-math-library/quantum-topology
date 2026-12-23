import Canon.GroupTheory.Nilpotent.PiGroup
import Canon.Topology.Homotopy.HomotopyGroup.Action
import Mathlib.RingTheory.Finiteness.Defs

universe u u' v w x

open scoped Topology

namespace Subgroup

/-- An A-central π-series of length `q` for an action of `π` on `G` given by its graph
(`act σ g h` says that `σ` sends `g` to `h`): an A-central series of the group `G` whose terms
are closed under the action and on whose quotients `H j / H (j + 1)` the action is trivial.
Original citation: May, Ponto, More Concise Algebraic Topology, §3.1.
See more: Ronan, Nilpotent Groups, Spaces and G-Spaces, Definitions 2.3.2, 2.3.4.
Catalogue: ht-def-nilpotent-space. -/
structure IsACentralRelSeries {G : Type u} [Group G] (A : ∀ (M : Type v) [CommGroup M], Prop)
    {π : Type w} (act : π → G → G → Prop) (H : ℕ → Subgroup G) (q : ℕ) : Prop where
  /-- `H` is an A-central series of `G` (quotients central and in `A`). -/
  isACentralSeries : IsACentralSeries A (ConjAct G) H q
  /-- Each term is closed under the action. -/
  act_mem : ∀ j ≤ q, ∀ (σ : π) (g h : G), act σ g h → g ∈ H j → h ∈ H j
  /-- The action is trivial on `H j / H (j + 1)`. -/
  act_mul_inv_mem : ∀ j < q, ∀ (σ : π) (g h : G), act σ g h → g ∈ H j → h * g⁻¹ ∈ H (j + 1)

end Subgroup

/-- A space `X` is A-nilpotent if at every basepoint `x` and for every `n ≥ 1` the group
`πₙ(X, x)`, with the action of `π₁(X, x)` of May–Ponto Definition 1.4.4 (conjugation for
`n = 1`), has an A-central `π₁(X, x)`-series. Nilpotent is `A = Ab`, R-nilpotent is `A = A_R`.
Original citation: May, Ponto, More Concise Algebraic Topology, §3.1.
See more: Ronan, Nilpotent Groups, Spaces and G-Spaces, Definition 2.3.4.
Catalogue: ht-def-nilpotent-space. -/
def IsANilpotentSpace (A : ∀ (M : Type v) [CommGroup M], Prop) (X : Type u)
    [TopologicalSpace X] : Prop :=
  ∀ (x : X) (n : ℕ), ∃ (H : ℕ → Subgroup (π_ (n + 1) X x)) (q : ℕ),
    Subgroup.IsACentralRelSeries A (HomotopyGroup.SMulRel (N := Fin (n + 1)) (y := x)) H q

namespace HomotopyGroup

variable {X : Type u} {Y : Type u'} [TopologicalSpace X] [TopologicalSpace Y]

/-- The homomorphism `f_* : πₙ(X, x) → πₙ(Y, f x)`, `[g] ↦ [f ∘ g]`, induced by a map `f`
(`n ≥ 1`).
Original citation: May, Ponto, More Concise Algebraic Topology, §4.3.
See more: May, Hopf algebra notes; May, A primer on spectral sequences.
Catalogue: ht-def-a-map-of-a-nilpotent-spaces. -/
def map (f : C(X, Y)) (x : X) (n : ℕ) : π_ (n + 1) X x →* π_ (n + 1) Y (f x) where
  toFun := Quotient.map (fun g ↦ ⟨f.comp g.1, fun y hy ↦ congrArg f (g.2 y hy)⟩)
    fun _ _ h ↦ h.map fun H ↦ H.compContinuousMap f
  map_one' := congrArg (Quotient.mk _) (GenLoop.ext _ _ fun _ ↦ rfl)
  map_mul' a b := Quotient.inductionOn₂ a b fun p q ↦ (congrArg (Quotient.map _ _)
    (HomotopyGroup.mul_spec (i := 0))).trans <| (congrArg (Quotient.mk _) (GenLoop.ext _ _
      fun y ↦ by simp only [GenLoop.transAt, GenLoop.copy, GenLoop.mk_apply,
        ContinuousMap.comp_apply, ContinuousMap.coe_mk]; split_ifs <;> rfl)).trans
          (HomotopyGroup.mul_spec (i := 0)).symm

end HomotopyGroup

/-- An A-morphism `f : G → K` of A-nilpotent π-groups, for actions of `π` given by their graphs and
given A-central π-series `G_j`, `K_j` of the same length whose quotients are given as objects of the
category `A`: `f` is π-equivariant, `f(G_j) ⊆ K_j`, and every induced map
`G_j / G_{j+1} → K_j / K_{j+1}` is a map of `A`. The usual definition asks only that there be such series; as
for `MonoidHom.IsAMorphism`, they are part of the data here.
Original citation: May, Ponto, More Concise Algebraic Topology, §4.3.
See more: May, Hopf algebra notes; May, A primer on spectral sequences.
Catalogue: ht-def-a-map-of-a-nilpotent-spaces. -/
def MonoidHom.IsARelMorphism (A : CommGroupSubcategory.{v, w}) {π : Type x} {G : Type u}
    {K : Type u'} [Group G] [Group K] (actG : π → G → G → Prop) (actK : π → K → K → Prop)
    {HG : ℕ → Subgroup G} {HK : ℕ → Subgroup K} {q : ℕ} (S : ComplementaryLemmas.SeriesQuotients A HG q)
    (T : ComplementaryLemmas.SeriesQuotients A HK q) (f : G →* K) : Prop :=
  (∀ (σ : π) (g h : G), actG σ g h → actK σ (f g) (f h)) ∧
    Subgroup.IsACentralRelSeries A.Obj actG HG q ∧ Subgroup.IsACentralRelSeries A.Obj actK HK q ∧
    (∀ j ≤ q, (HG j).map f ≤ HK j) ∧
    ∀ j, ∃ φ : S.carrier j →* T.carrier j, A.Hom (S.str j) (T.str j) φ ∧
      ∀ (g : HG j) (k : HK j), f g = k → φ (S.proj j g) = T.proj j k

/-- A map `f : X → Y` of A-nilpotent spaces is an A-map if at every basepoint `x` and for every
`n ≥ 1` the induced `f_* : πₙ(X, x) → πₙ(Y, f x)` is an A-morphism of `π₁(X, x)`-groups, `π₁(X, x)`
acting on `πₙ(Y, f x)` through `f_* : π₁(X, x) → π₁(Y, f x)`, for given A-central
`π₁(X, x)`-series of the two groups whose quotients are given as objects of `A`.
Original citation: May, Ponto, More Concise Algebraic Topology, §4.3.
See more: May, Hopf algebra notes; May, A primer on spectral sequences.
Catalogue: ht-def-a-map-of-a-nilpotent-spaces. -/
def ContinuousMap.IsAMap (A : CommGroupSubcategory.{v, w}) {X : Type u} {Y : Type u'}
    [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y))
    {HX : ∀ (x : X) (n : ℕ), ℕ → Subgroup (π_ (n + 1) X x)}
    {HY : ∀ (x : X) (n : ℕ), ℕ → Subgroup (π_ (n + 1) Y (f x))} {q : X → ℕ → ℕ}
    (S : ∀ x n, ComplementaryLemmas.SeriesQuotients A (HX x n) (q x n))
    (T : ∀ x n, ComplementaryLemmas.SeriesQuotients A (HY x n) (q x n)) : Prop :=
  ∀ (x : X) (n : ℕ), (HomotopyGroup.map f x n).IsARelMorphism A
    (HomotopyGroup.SMulRel (N := Fin (n + 1)) (y := x))
    (fun α ↦ HomotopyGroup.SMulRel (N := Fin (n + 1)) (FundamentalGroup.Concat.map f rfl α))
    (S x n) (T x n)

namespace CommGroupSubcategory

/-- The category of the `R`-modules with property `P`, as a category of abelian groups: an abelian
group is an object of it with each of its `R`-module structures that has the property, and the maps
between two objects are the `R`-linear homomorphisms.
Original citation: May, Ponto, More Concise Algebraic Topology, §4.3.
See more: May, Hopf algebra notes; May, A primer on spectral sequences.
Catalogue: ht-not-r-morphisms-r-maps-and-fr-maps. -/
def ofModules (R : Type w) [CommRing R]
    (P : ∀ (M : Type v) [AddCommGroup M] [Module R M], Prop) :
    CommGroupSubcategory.{v, max v w} where
  Str M _ := {_s : Module R (Additive M) // P (Additive M)}
  Hom {M N} _ _ s t φ :=
    @IsLinearMap R (Additive M) (Additive N) _ _ _ s.1 t.1 (MonoidHom.toAdditive φ)
  id_mem s := @IsLinearMap.mk _ _ _ _ _ _ s.1 s.1 _ (fun _ _ ↦ rfl) fun _ _ ↦ rfl
  comp_mem {_ _ _ _ _ _ s t r f g} hf hg := @IsLinearMap.mk _ _ _ _ _ _ s.1 r.1 _
    (map_add (MonoidHom.toAdditive (g.comp f)))
    fun c m ↦ (congrArg (MonoidHom.toAdditive g)
      (@IsLinearMap.map_smul _ _ _ _ _ _ s.1 t.1 _ hf c m)).trans
      (@IsLinearMap.map_smul _ _ _ _ _ _ t.1 r.1 _ hg c _)

/-- `A_R`: the category of `R`-modules, as a category of abelian groups. An R-morphism is an
`A_R`-morphism and an R-map an `A_R`-map.
Original citation: May, Ponto, More Concise Algebraic Topology, §4.3.
See more: May, Hopf algebra notes; May, A primer on spectral sequences.
Catalogue: ht-not-r-morphisms-r-maps-and-fr-maps. -/
def modules (R : Type w) [CommRing R] : CommGroupSubcategory.{v, max v w} :=
  ofModules R fun _ _ _ ↦ True

/-- `fA_R`: the category of finitely generated `R`-modules, as a category of abelian groups (the
source takes `R` Noetherian). fR-nilpotent means `fA_R`-nilpotent, an fR-map is an `fA_R`-map, and
f-nilpotent is the case `R = ℤ`.
Original citation: May, Ponto, More Concise Algebraic Topology, §4.5.
See more: Warner, Topics in Topology and Homotopy Theory, arXiv:2007.02467, §5.
Catalogue: ht-not-fr-nilpotent-groups-and-spaces-f-nilpotent. -/
def finiteModules (R : Type w) [CommRing R] : CommGroupSubcategory.{v, max v w} :=
  ofModules R fun M _ _ ↦ Module.Finite R M

end CommGroupSubcategory
