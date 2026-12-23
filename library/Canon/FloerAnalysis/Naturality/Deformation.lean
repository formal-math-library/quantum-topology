/-
Continuation between analytic data with different complex structures on one embedded diagram.
-/
import Canon.FloerAnalysis.Naturality.Continuation
import Canon.FloerAnalysis.Naturality.DiagramImage
import Canon.FloerAnalysis.Naturality.Vertex

/-!
# Deformations of analytic data

Let two records of one embedded diagram have their complex structures and paths `(j, J_s)` and
`(j', J'_s)`.  A deformation from the first to the second is a family over the strip, on the
symmetric product of the first, whose structures at the time `t` are nearly symmetric for a
complex structure `j_t` and its data, and which is `J_s` and `J'_s` near the two ends.  The strips
of index zero of a generic one give the map of Floer groups.

The symmetric products of different complex structures are different smooth manifolds.  They
are identified by diffeomorphisms that, seen through the identity of the embedded surfaces, form
an isotopy which starts at the identity and keeps both tori and the divisor of the basepoint.

## Main definitions

* `FloerAnalysis.IsDeformationFamily`: the families over the strip between two data, with values
  in given sets of structures.
* `FloerAnalysis.IsGenericDeformation`, `FloerAnalysis.IsJoinedByDeformation`: the generic ones.
* `FloerAnalysis.deformationChainMap`, `FloerAnalysis.IsDeformationMap`: the maps of complexes and
  of Floer groups of such a family.
-/

open scoped Manifold ContDiff Polynomial

open HeegaardFloer

namespace FloerAnalysis

variable {X : BasedThreeManifold}

/-- The unordered tuples with a repeated point. -/
def repeatedTuples (S : Type*) [TopologicalSpace S] (d : ℕ) : Set (SymmetricProductSpace S d) :=
  SymmetricProductSpace.mk '' {p | ¬ Function.Injective p}

/-- The divisor `{z} × Sym^{d-1}(S)` of the unordered tuples that contain the point `z`. -/
def pointDivisor {S : Type*} [TopologicalSpace S] (d : ℕ) (z : S) :
    Set (SymmetricProductSpace S d) :=
  SymmetricProductSpace.mk '' {p | ∃ k, p k = z}

/-- The maps `F t` are diffeomorphisms from the symmetric product of `D` to that of `E t`.  Seen
through the identifications `h t` of the embedded surfaces they are an isotopy `G` that fixes both
tori pointwise and keeps the divisor of the basepoint; it is continuous in time and point
together, and smooth away from the repeated tuples. -/
def IsTrivialisation (D : AnalyticDiagram X.orientation) (E : ℝ → AnalyticDiagram X.orientation)
    (h : ∀ t, D.Surface → (E t).Surface) (F : ∀ t, D.SymProduct → (E t).SymProduct) : Prop :=
  ∃ G : ℝ → D.SymProduct → D.SymProduct,
    (∀ t,
      ContMDiff 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) 𝓘(ℝ, Fin ((E t).genus + 1 - 1) → ℂ) ∞ (F t) ∧
      Function.Bijective (F t) ∧
      (∀ x, Function.Bijective
        (mfderiv 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) 𝓘(ℝ, Fin ((E t).genus + 1 - 1) → ℂ) (F t) x)) ∧
      (∀ x, Carries (h t) (G t x) (F t x)) ∧
      (∀ x ∈ torus (Set.range ∘ D.lower) ∪ torus (Set.range ∘ D.upper), G t x = x) ∧
      ∀ x, G t x ∈ pointDivisor _ D.basepoint ↔ x ∈ pointDivisor _ D.basepoint) ∧
    Continuous (fun p : ℝ × D.SymProduct => G p.1 p.2) ∧
    ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ))
      𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) ∞ (fun p : ℝ × D.SymProduct => G p.1 p.2)
      {p | p.2 ∉ repeatedTuples _ _ ∧ G p.1 p.2 ∉ repeatedTuples _ _}

/-- The map `F` carries the field `K` on the symmetric product of `D` to the field `N` on that
of `C`: `dF ∘ K = N ∘ dF`. -/
def CarriesField {D C : AnalyticDiagram X.orientation} (F : D.SymProduct → C.SymProduct)
    (K : EndomorphismField 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) D.SymProduct)
    (N : EndomorphismField 𝓘(ℝ, Fin (C.genus + 1 - 1) → ℂ) C.SymProduct) : Prop :=
  ∀ x v,
    mfderiv 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) 𝓘(ℝ, Fin (C.genus + 1 - 1) → ℂ) F x (K x v) =
      N (F x) (mfderiv 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) 𝓘(ℝ, Fin (C.genus + 1 - 1) → ℂ) F x v)

/-- The family `K = K_{s,t}` on the symmetric product of `D` is a *deformation of analytic data*
from `(D, J)` to `(D', J')`, with the diagrams `E t`, the sets of fields `U t`, the
trivialisations `F t` and `F'` and the number `T`: every `E t` is the embedded diagram `D` with a
complex structure `j_t` and data of its own, `j_t` moves continuously, and `F t` carries every
`K_{s,t}` to a structure in `U t` that is nearly symmetric for the data of `E t`; for `t < -T` the
data are those of `D` and `K_{s,t} = J_s`, for `t > T` they are those of `D'` and `F'` carries
`K_{s,t}` to `J'_s`.  For one diagram, one set and the identity throughout it is a family of paths
in that set from `J` to `J'`.

See more: ozsvath-szabo-holomorphic-disks p.50 ; ozsvath-szabo-holomorphic-disks p.48 ; jtz-naturality-mapping-class p.98
Convention: generalises p.48 (constant E, U, F): U is any sets, as in `IsStripFamily`, Thm 3.15's in `IsGenericDeformation`; as j, η, V of JTZ p.98 move, E t is D but for them, marks and circles' order or parametrisation, compared by a trivialisation keeping both tori and z's divisor; U, data but j may jump. -/
def IsDeformationFamily (D : AnalyticDiagram X.orientation) (J : D.StructurePath)
    (D' : AnalyticDiagram X.orientation) (J' : D'.StructurePath) (T : ℝ)
    (E : ℝ → AnalyticDiagram X.orientation)
    (U : ∀ t, Set (EndomorphismField 𝓘(ℝ, Fin ((E t).genus + 1 - 1) → ℂ) (E t).SymProduct))
    (F : ∀ t, D.SymProduct → (E t).SymProduct) (F' : D.SymProduct → D'.SymProduct)
    (K : StripFamily 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) D.SymProduct) : Prop :=
  IsAlmostComplexFamily 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) K ∧
    (∀ t < -T, (⟨E t, F t⟩ : (C : AnalyticDiagram X.orientation) × (D.SymProduct → C.SymProduct)) =
        ⟨D, id⟩ ∧ ∀ s ∈ Set.Icc (0 : ℝ) 1, K s t = J s) ∧
    (∀ t : ℝ, T < t →
      (⟨E t, F t⟩ : (C : AnalyticDiagram X.orientation) × (D.SymProduct → C.SymProduct)) =
        ⟨D', F'⟩ ∧ ∀ s ∈ Set.Icc (0 : ℝ) 1, CarriesField F' (K s t) (J' s)) ∧
    ∃ h : ∀ t, D.Surface → (E t).Surface,
      (∀ t, ∃ e : D.Surface ≃ₜ (E t).Surface, ⇑e = h t ∧
        IsImageDiagram (Diffeomorph.refl (𝓡 3) X.carrier ∞) D (E t) e) ∧
      IsTrivialisation D E h F ∧
      Continuous (fun p : ℝ × TangentBundle 𝓘(ℝ, ℂ) D.Surface =>
        (⟨D.inclusion p.2.1, mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (E p.1).inclusion (h p.1 p.2.1)
          (Complex.I • (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (h p.1) p.2.1 p.2.2))⟩ :
          TangentBundle (𝓡 3) X.carrier)) ∧
      ∀ t : ℝ, ∀ s ∈ Set.Icc (0 : ℝ) 1, ∃ N ∈ U t,
        IsNearlySymmetric (Set.range ∘ (E t).lower) (Set.range ∘ (E t).upper) (E t).marked
            (E t).nearDiagonal (E t).metric N ∧
          CarriesField (F t) (K s t) N

/-- The deformation is *generic*: at every time its structures lie in a contractible open
neighbourhood of `Sym(j_t)` among the nearly symmetric structures in which no sphere bubbles off at
a generator, and the family is regular, so that the moduli spaces of its time-dependent strips are
smoothly cut out and those of index zero are finite in each class.

See more: ozsvath-szabo-holomorphic-disks p.50 ; jtz-naturality-mapping-class p.98 ; ozsvath-szabo-holomorphic-disks p.48
Convention: generic means regular, each U t as in Theorem 3.15: the moduli spaces are as transversality and compactness make them, not membership of a residual set; U and the data but j may jump in time; finiteness over all classes of one multiplicity needs admissibility and is left to the statements. -/
def IsGenericDeformation (D : AnalyticDiagram X.orientation) (J : D.StructurePath)
    (D' : AnalyticDiagram X.orientation) (J' : D'.StructurePath) (T : ℝ)
    (E : ℝ → AnalyticDiagram X.orientation) (F : ∀ t, D.SymProduct → (E t).SymProduct)
    (F' : D.SymProduct → D'.SymProduct)
    (K : StripFamily 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) D.SymProduct) : Prop :=
  (∃ U, (∀ t, GenericPaths.IsNeighbourhoodFor (E t) (U t)) ∧
      IsDeformationFamily D J D' J' T E U F F' K) ∧
    IsRegularStripFamily (Set.range ∘ D.lower) (Set.range ∘ D.upper) K

/-- The pairs `(D, J)` and `(D', J')` of a diagram and a path are *joined by a generic
deformation*: some generic family over the strip goes from the first to the second.

See more: ozsvath-szabo-holomorphic-disks p.50 ; jtz-naturality-mapping-class p.98
Convention: the two are records of one embedded diagram, whose complex structures and data may differ; the ends are equalities of these records. -/
def IsJoinedByDeformation (D : AnalyticDiagram X.orientation) (J : D.StructurePath)
    (D' : AnalyticDiagram X.orientation) (J' : D'.StructurePath) : Prop :=
  ∃ T E F F' K, IsGenericDeformation D J D' J' T E F F' K

/-- The coefficient of `[y, i - n]` in the image of `[x, i]` under the chain map of a family:
the number of its strips of index zero and multiplicity `n` from `x` to the point that `F'`
carries to `y`. -/
noncomputable def deformationCount {D D' : AnalyticDiagram X.orientation}
    (F' : D.SymProduct → D'.SymProduct)
    (K : StripFamily 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) D.SymProduct)
    (x : D.Generator) (y : D'.Generator) (n : ℤ) : ZMod 2 :=
  ∑ᶠ x' ∈ F' ⁻¹' {y.1}, continuationCount (Set.range ∘ D.lower) (Set.range ∘ D.upper)
    D.basepoint K x.1 x' n

/-- The map of complexes of flavour `f` of a family between two data, on the generators of the
`Spin^c` structure `s`: `[x, i] ↦ ∑ #M_K(φ) [y, i - n_z(φ)]`, the sum over the classes of index
zero, the generators of the two diagrams being matched by `F'`. -/
noncomputable def deformationChainMap (f : Flavour) (s : Manifold.VectorFieldClass (𝓡 3) X.carrier)
    {D D' : AnalyticDiagram X.orientation} (F' : D.SymProduct → D'.SymProduct)
    (K : StripFamily 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) D.SymProduct) :
    (↥(D.spinGenerators s) × f.levels →₀ ZMod 2) →ₗ[ZMod 2]
      (↥(D'.spinGenerators s) × f.levels →₀ ZMod 2) :=
  levelMap (fun (x : D.spinGenerators s) (y : D'.spinGenerators s) =>
    deformationCount F' K x.1 y.1) f.levels

/-- The *continuation map of a change of analytic data* from `(D, J)` to `(D', J')`, on the
generators of the `Spin^c` structure `s`: for a generic deformation from the one to the other,
`m` is induced by `[x, i] ↦ ∑ #M_K(φ) [y, i - n_z(φ)]`, the sum over the classes `φ` of index
zero, the generators of the two being identified by the identity of the embedded surface.

See more: jtz-naturality-mapping-class p.98 ; ozsvath-szabo-holomorphic-disks p.50 ; ozsvath-szabo-holomorphic-disks p.49
Convention: Φ of JTZ p.98 on homology, mod 2: D, D' record one embedded diagram, for (j,J_s), (j',J'_s); p.49's if D'=D; sums finite for D admissible as f asks (strongly for -, ∞), left to statements, infinite ones zero; inducing m asks commuting with ∂; one family asked: independence, small steps are theorems. -/
def IsDeformationMap (f : Flavour) (s : Manifold.VectorFieldClass (𝓡 3) X.carrier)
    (D : AnalyticDiagram X.orientation) (J : D.StructurePath)
    (D' : AnalyticDiagram X.orientation) (J' : D'.StructurePath)
    (m : D.homology J f (D.spinGenerators s) →ₗ[(ZMod 2)[X]]
      D'.homology J' f (D'.spinGenerators s)) : Prop :=
  ∃ T E F F' K, IsGenericDeformation D J D' J' T E F F' K ∧
    InducesOnHomology (deformationChainMap f s F' K) m

end FloerAnalysis
