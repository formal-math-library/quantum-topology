/-
Defect data whose spheres are topological manifolds with smooth strata.
-/
import Canon.AlgebraicTopology.TQFT.Defect.LocalModels

/-!
# Defect data by manifolds with smooth strata

A decorated stratified manifold is a topological manifold with smooth oriented strata, each with a
label.  Defect data are defined together with the decorated neighbourhoods that they allow, by
recursion on the dimension: data of dimension `n + 1` are data of dimension `n` for the strata of
positive dimension, a set of labels of points and, around a point with a given label and sign, a
class of decorated spheres of dimension `n`.

## Main definitions

* `OrientedStratified.Decorated C L X`: stratified manifolds with labelled strata.
* `OrientedStratified.Decorated.Equivalent`, `OrientedStratified.Decorated.IsModelledAt`:
  isomorphisms and local models.
* `OrientedStratified.SphereClass N`: the decorated spheres modelled on `N`, up to isomorphism.
* `DefectTQFT.adjacencyLevel n`: systems of adjacency maps and the neighbourhoods they allow.
* `DefectTQFT.ManifoldDefectData n`: defect data.
-/

open Set Topology

noncomputable section

universe u v w

namespace OrientedStratified

/-- A decorated stratified manifold: a topological manifold of dimension `n` with smooth oriented
strata, each `i`-stratum with a label in `L i`. -/
structure Decorated (C : ∀ j, Set (Fin j → ℝ)) {n : ℕ} (L : Fin (n + 1) → Type v) (X : Type w)
    [TopologicalSpace X] extends Stratification C n X where
  /-- The dimension and the label of the stratum of a point. -/
  label : X → Σ i, L i
  mem_stratum : ∀ x, x ∈ toStratification.stratum (label x).1
  isLocallyConstant : ∀ j, IsLocallyConstant fun x : toStratification.stratum j => label x

namespace Decorated

variable {C : ∀ j, Set (Fin j → ℝ)} {n : ℕ} {L : Fin (n + 1) → Type v}

/-- Near `x` the map `f` is an isomorphism of stratified manifolds that preserves all orientations,
and it keeps the label of `x`. -/
def IsIsoAt {X Y : Type w} [TopologicalSpace X] [TopologicalSpace Y] (S : Decorated C L X)
    (T : Decorated C L Y) (f : X → Y) (x : X) : Prop :=
  S.IsOrientedIsoAt T.toStratification f x ∧ T.label (f x) = S.label x

/-- The manifolds `S` and `T` are isomorphic: a homeomorphism keeps the labels and is on each
stratum a diffeomorphism preserving orientations. -/
def Equivalent {X Y : Type w} [TopologicalSpace X] [TopologicalSpace Y] (S : Decorated C L X)
    (T : Decorated C L Y) : Prop :=
  ∃ h : X ≃ₜ Y, ∀ x, S.IsIsoAt T h x

/-- The manifold with the orientations of all strata reversed. -/
def rev {X : Type w} [TopologicalSpace X] (S : Decorated C L X) : Decorated C L X where
  toStratification := S.toStratification.rev
  label := S.label
  mem_stratum := S.mem_stratum
  isLocallyConstant := S.isLocallyConstant

/-- Some model in `N` is isomorphic, with labels and orientations, to an open neighbourhood
of `x`. -/
def IsModelledAt {X : Type} [TopologicalSpace X] (N : Set (Decorated C L (Euc n)))
    (S : Decorated C L X) (x : X) : Prop :=
  ∃ T ∈ N, ∃ f : Euc n → X, IsOpenEmbedding f ∧ x ∈ range f ∧ ∀ y, T.IsIsoAt S f y

section Models

variable {L : Fin (n + 2) → Type v}

/-- The label of a stratum of one dimension more. -/
def raise (x : Σ i : Fin (n + 1), L i.succ) : Σ i, L i := ⟨x.1.succ, x.2⟩

/-- The product with the line: each stratum has the label of its factor. -/
def lineCylinder (S : Decorated fullSpace (fun i : Fin (n + 1) => L i.succ) (Euc n)) :
    Decorated fullSpace L (Euc (n + 1)) where
  toStratification := S.toStratification.lineCylinder
  label y := raise (S.label (eucProdHomeomorph n y).1)
  mem_stratum y := Stratification.mem_stratumOf_prodSkeleton.2 (S.mem_stratum _)
  isLocallyConstant
    | 0 => (IsLocallyConstant.iff_exists_open _).2 fun x => absurd x.2.1 id
    | j + 1 => (((S.isLocallyConstant j).comp raise).comp_continuous
        (f := fun y : S.toStratification.lineCylinder.stratum (j + 1) =>
          (⟨(eucProdHomeomorph n y).1, Stratification.mem_stratumOf_prodSkeleton.1 y.2⟩ :
            S.toStratification.stratum j)) (by fun_prop) :)

open scoped Classical in
/-- The open cone over a decorated sphere: the origin is a point stratum with the label `a` and the
sign `ε`, and the rays over a stratum of the sphere have its label. -/
def cone (S : Decorated fullSpace (fun i : Fin (n + 1) => L i.succ) (UnitSphere n)) (a : L 0)
    (ε : ℤˣ) : Decorated fullSpace L (Euc (n + 1)) where
  toStratification := S.toStratification.cone ε
  label y := if h : y = 0 then ⟨0, a⟩ else raise (S.label (direction y h))
  mem_stratum y := by
    split_ifs with h
    · exact ⟨h, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
    · exact mem_stratumOf_coneSkeleton.2 ⟨h, S.mem_stratum _⟩
  isLocallyConstant
    | 0 => IsLocallyConstant.of_constant _ fun x y => by
        rw [dif_pos (show (x : Euc (n + 1)) = 0 from x.2.1),
          dif_pos (show (y : Euc (n + 1)) = 0 from y.2.1)]
    | j + 1 => (congrArg IsLocallyConstant (funext fun y => dif_neg
        (mem_stratumOf_coneSkeleton.1 y.2).1)).mpr (((S.isLocallyConstant j).comp
          raise).comp_continuous (continuous_fst.comp
            (coneStratumHomeomorph S.skeleton j).continuous))

end Models

end Decorated

variable {n : ℕ} {L : Fin (n + 1) → Type v}

/-- The decorated stratified manifolds on the standard oriented sphere of dimension `n` that have a
neighbourhood in `N` around every point. -/
def modelledSpheres (N : Set (Decorated fullSpace L (Euc n))) :
    Set (Decorated fullSpace L (UnitSphere n)) :=
  {S | S.IsFrontierFinite univ ∧ S.IsSphereOriented ∧ S.IsTopOriented ∧ ∀ x, S.IsModelledAt N x}

/-- The decorated spheres with neighbourhoods in `N`, up to isomorphism. -/
def SphereClass (N : Set (Decorated fullSpace L (Euc n))) : Type v :=
  Quot fun S T : modelledSpheres N => S.1.Equivalent T.1

/-- The spheres of the class `c'` are those of `c` with the orientations of all strata reversed. -/
def SphereClass.IsReverse {N : Set (Decorated fullSpace L (Euc n))} (c c' : SphereClass N) : Prop :=
  ∃ S T : modelledSpheres N, Quot.mk _ S = c ∧ Quot.mk _ T = c' ∧ S.1.rev.Equivalent T.1

end OrientedStratified

namespace DefectTQFT

open OrientedStratified

/-- For each family of label sets, the systems of adjacency maps of dimension `n`, and the decorated
neighbourhoods that such a system allows. -/
structure AdjacencyLevel (n : ℕ) where
  /-- The systems of adjacency maps. -/
  Maps : (Fin (n + 1) → Type u) → Type u
  /-- The neighbourhoods that they allow. -/
  models : ∀ {L}, Maps L → Set (Decorated fullSpace L (Euc n))

/-- The systems of adjacency maps and their neighbourhoods, by recursion.  In dimension `0` there is
nothing to choose and the neighbourhoods are labelled points with a sign.  In dimension `n + 1`
there is one more map `f`, taking the label of a point and a sign to a class of decorated spheres of
dimension `n`, the two signs giving reversed spheres; the neighbourhoods are the products with the
line of those in dimension `n`, and the cones over the spheres in `f x ε`, with a cone point of
label `x` and sign `ε`. -/
def adjacencyLevel : (n : ℕ) → AdjacencyLevel.{u} n
  | 0 => ⟨fun _ => PUnit, fun _ => {T | T.IsTopOriented}⟩
  | n + 1 =>
    { Maps := fun L => Σ F : (adjacencyLevel n).Maps fun i => L i.succ,
        {f : L 0 → ℤˣ → SphereClass ((adjacencyLevel n).models F) //
          ∀ x, (f x 1).IsReverse (f x (-1))}
      models := fun F => Decorated.lineCylinder '' (adjacencyLevel n).models F.1 ∪
        {T | ∃ x ε S, Quot.mk _ S = F.2.1 x ε ∧ T = S.1.cone x ε} }

/-- Defect data of dimension `n` over topological manifolds with smooth strata: sets of labels for
the strata of each dimension `i ≤ n`, with a label for `i = n`, and adjacency maps taking the label
of an `i`-stratum and a sign to the class of the decorated sphere of dimension `n - i - 1` around
such a stratum.

See more: carqueville-runkel-schaumann-orbifolds-defect-tqft p.12
See more: carqueville-runkel-schaumann-orbifolds-defect-tqft p.13
See more: carqueville-runkel-schaumann-orbifolds-defect-tqft p.14 -/
structure ManifoldDefectData (n : ℕ) where
  /-- The labels of the strata of each dimension. -/
  Label : Fin (n + 1) → Type u
  nonempty_label : Nonempty (Label (Fin.last n))
  /-- The adjacency maps. -/
  adjacency : (adjacencyLevel n).Maps Label

end DefectTQFT

end
