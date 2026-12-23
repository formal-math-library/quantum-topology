import Canon.Geometry.Manifold.GenericMap.Multijet
import Canon.Lemmas.Geometry.Manifold.JetBundle.Multijet

/-!
# Generic maps of a surface to the plane

A smooth map of a surface to the plane is generic when its jets and its multijets are transverse
to a list of strata of the jet spaces and of the multijet spaces.

## Main definitions

* `Manifold.IsGenericPlaneMap`: the map `f : Σ → ℝ²` is generic.
* `Manifold.IsTransverseToSetAt`: a map of manifolds is transverse at a point to a subset of the
  target, given near the image of the point as the zero set of a submersion.
* `Manifold.IsMultijetTransverseToSet`: the multijet of a map is transverse to a subset of the
  multijet space at every tuple of pairwise distinct points.
-/

open Set Filter
open scoped Manifold ContDiff Topology

noncomputable section
namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] (I' : ModelWithCorners ℝ E' H') {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

/-- The map `g : P → Q` of manifolds is transverse at the point `x` to the subset `S` of `Q`, in
the local form: if `g x` lies in `S`, then near `g x` the set `S` is the zero set of a smooth map
`φ` to some `ℝ^c`, and the composite of the differentials of `g` at `x` and of `φ` at `g x`, the
differential of `φ ∘ g` at `x`, is onto. Then `φ` is a submersion at `g x`, so that `S` is near
`g x` a submanifold of codimension `c` with tangent space `ker dφ`, and the condition says that
this tangent space and the image of the differential of `g` at `x` span the tangent space of `Q`
at `g x`. Nothing is asked if `g x` is not in `S`; the condition fails if `g x` is in `S` and `S`
is not the zero set of a submersion near `g x`. -/
def IsTransverseToSetAt {EP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP] {HP : Type*}
    [TopologicalSpace HP] (IP : ModelWithCorners ℝ EP HP) {EQ : Type*} [NormedAddCommGroup EQ]
    [NormedSpace ℝ EQ] {HQ : Type*} [TopologicalSpace HQ] (IQ : ModelWithCorners ℝ EQ HQ)
    {P : Type*} [TopologicalSpace P] [ChartedSpace HP P] {Q : Type*} [TopologicalSpace Q]
    [ChartedSpace HQ Q] (g : P → Q) (S : Set Q) (x : P) : Prop :=
  g x ∈ S → ∃ (c : ℕ) (φ : Q → Fin c → ℝ), ∃ U ∈ 𝓝 (g x),
    ContMDiffOn IQ 𝓘(ℝ, Fin c → ℝ) ∞ φ U ∧ S ∩ U = φ ⁻¹' {0} ∩ U ∧
    Function.Surjective ((mfderiv IQ 𝓘(ℝ, Fin c → ℝ) φ (g x)).comp (mfderiv IP IQ g x))

/-- The multijet `j^k f : M^(s) → J^k(M, N)` of `f`, a map of the open set `M^(s)` of the tuples
of pairwise distinct points of `M` to the multijet space, is transverse to the subset `S` of the
multijet space at every tuple, in the local form `IsTransverseToSetAt`. The multijet space
carries its structure of smooth manifold, that of an open set of the product of the jet spaces
(`MultijetSpace.instChartedSpace`). -/
def IsMultijetTransverseToSet [FiniteDimensional ℝ E] [CompleteSpace E'] [T2Space M]
    [IsManifold I ∞ M] [IsManifold I' ∞ N] [I.Boundaryless] [I'.Boundaryless] {s : ℕ}
    (k : Fin s → ℕ) (S : Set (MultijetSpace I I' M N k)) (f : C^∞⟮I, M; I', N⟯) : Prop :=
  ∀ x : (⟨{y : Fin s → M | Function.Injective y}, MultijetSpace.isOpen_setOf_injective s⟩ :
      TopologicalSpace.Opens (Fin s → M)),
    IsTransverseToSetAt (ModelWithCorners.pi fun _ : Fin s => I)
      (ModelWithCorners.pi fun i => 𝓘(ℝ, JetSpace.Model E E' (k i)))
      (fun y : (⟨{y : Fin s → M | Function.Injective y}, MultijetSpace.isOpen_setOf_injective s⟩ :
        TopologicalSpace.Opens (Fin s → M)) => multijet I I' k f ⟨y.1, y.2⟩) S x

/-- A smooth map `f : Σ → ℝ²` of a surface is **generic**: its jets and its multijets are
transverse to the strata that follow.

(1) For `r = 1, 2, 3` the jet `j^r f : Σ → J^r(Σ, ℝ²)` is transverse to the singularity strata
of `J^r(Σ, ℝ²)`: to `S[01]`, `S[11]` and the corank-`2` Thom–Boardman stratum `S₂` in `J¹`, to
their refinements `S[01],0`, `S[01],1`, `S[11],0`, `S[11],1` in `J²`, and to `S[01],1,0` and
`S[01],1,1` in `J³`.

(2) The multijet of `f` is transverse to `(S[11] × S[11]) ∩ β⁻¹(Δ)` and to
`(S[11] × S[01]) ∩ β⁻¹(Δ)` in `J^{(1,1)}(Σ, ℝ²)`, to `(S[01] × S[01],1) ∩ β⁻¹(Δ)` in
`J^{(1,2)}(Σ, ℝ²)`, to `(S[01],0 × S[01],0) ∩ β⁻¹(Δ)` in `J^{(2,2)}(Σ, ℝ²)`, to
`(S[01] × S[01] × S[01]) ∩ β⁻¹(Δ)` in `J^{(1,1,1)}(Σ, ℝ²)`, and to the tangency locus `T` in
`J^{(2,2)}(Σ, ℝ²)`: the part `doubleFoldStratum _ _ true` of the double-fold stratum, the pairs
of fold jets with a common target point whose differentials have the same image line. Here `β`
sends a multijet to its target points and `Δ` is the diagonal of `(ℝ²)^s`, so that `β⁻¹(Δ)` is
`MultijetSpace.coincidenceLocus`.

The jet spaces and the multijet spaces carry their structures of smooth manifolds
(`JetSpace.instChartedSpace`, `MultijetSpace.instChartedSpace`). Transversality to a stratum `S`
is read locally (`IsTransverseToSetAt`, `IsMultijetTransverseToSet`): at a point whose jet lies
in `S`, the stratum is near that jet the zero set of a smooth map `φ` to some `ℝ^c` and the
differential of `φ ∘ j f` at the point is onto; then `S` is a submanifold near the jet, and its
tangent space there and the image of the differential of `j f` span the tangent space of the jet
space.

See more: schommer-pries-thesis-2d-extended-tqft p.75
See more: schommer-pries-thesis-2d-extended-tqft p.76
See more: schommer-pries-thesis-2d-extended-tqft p.77; schommer-pries-thesis-2d-extended-tqft p.75
Convention: `Σ` is a Hausdorff smooth manifold modelled on `ℝ × ℝ`, without boundary; at a point whose jet lies in a stratum that is not, near that jet, the zero set of a submersion, transversality to that stratum is False. -/
def IsGenericPlaneMap {X : Type*} [TopologicalSpace X] [ChartedSpace (ℝ × ℝ) X]
    [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ X] [T2Space X]
    (f : C^∞⟮𝓘(ℝ, ℝ × ℝ), X; 𝓘(ℝ, Fin 2 → ℝ), Fin 2 → ℝ⟯) : Prop :=
  (∀ S ∈ ({JetSpace.planeStratum 0 1, JetSpace.planeStratum 1 1, JetSpace.thomBoardmanStratum 2} :
      Set (Set (JetSpace 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin 2 → ℝ) X (Fin 2 → ℝ) 1))), ∀ x,
    IsTransverseToSetAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, JetSpace.Model (ℝ × ℝ) (Fin 2 → ℝ) 1)
      (jet 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin 2 → ℝ) 1 f) S x) ∧
  (∀ S ∈ ({JetSpace.planeStratumTwo 0 1 0, JetSpace.planeStratumTwo 0 1 1,
      JetSpace.planeStratumTwo 1 1 0, JetSpace.planeStratumTwo 1 1 1} :
      Set (Set (JetSpace 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin 2 → ℝ) X (Fin 2 → ℝ) 2))), ∀ x,
    IsTransverseToSetAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, JetSpace.Model (ℝ × ℝ) (Fin 2 → ℝ) 2)
      (jet 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin 2 → ℝ) 2 f) S x) ∧
  (∀ S ∈ ({JetSpace.planeStratumThree 0, JetSpace.planeStratumThree 1} :
      Set (Set (JetSpace 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin 2 → ℝ) X (Fin 2 → ℝ) 3))), ∀ x,
    IsTransverseToSetAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, JetSpace.Model (ℝ × ℝ) (Fin 2 → ℝ) 3)
      (jet 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin 2 → ℝ) 3 f) S x) ∧
  IsMultijetTransverseToSet 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin 2 → ℝ) (fun _ : Fin 2 => 1)
    {p | (∀ i, p.1 i ∈ JetSpace.planeStratum 1 1) ∧
      p ∈ MultijetSpace.coincidenceLocus 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin 2 → ℝ) X (Fin 2 → ℝ) _} f ∧
  IsMultijetTransverseToSet 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin 2 → ℝ) (fun _ : Fin 2 => 1)
    {p | p.1 0 ∈ JetSpace.planeStratum 1 1 ∧ p.1 1 ∈ JetSpace.planeStratum 0 1 ∧
      p ∈ MultijetSpace.coincidenceLocus 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin 2 → ℝ) X (Fin 2 → ℝ) _} f ∧
  IsMultijetTransverseToSet 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin 2 → ℝ) ![1, 2]
    {p | p.1 0 ∈ JetSpace.planeStratum 0 1 ∧ p.1 1 ∈ JetSpace.planeStratumTwo 0 1 1 ∧
      p ∈ MultijetSpace.coincidenceLocus 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin 2 → ℝ) X (Fin 2 → ℝ) _} f ∧
  IsMultijetTransverseToSet 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin 2 → ℝ) (fun _ : Fin 2 => 2)
    {p | (∀ i, p.1 i ∈ JetSpace.planeStratumTwo 0 1 0) ∧
      p ∈ MultijetSpace.coincidenceLocus 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin 2 → ℝ) X (Fin 2 → ℝ) _} f ∧
  IsMultijetTransverseToSet 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin 2 → ℝ) (fun _ : Fin 3 => 1)
    {p | (∀ i, p.1 i ∈ JetSpace.planeStratum 0 1) ∧
      p ∈ MultijetSpace.coincidenceLocus 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin 2 → ℝ) X (Fin 2 → ℝ) _} f ∧
  IsMultijetTransverseToSet 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin 2 → ℝ) (fun _ : Fin 2 => 2)
    (doubleFoldStratum 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin 2 → ℝ) true) f

end Manifold
