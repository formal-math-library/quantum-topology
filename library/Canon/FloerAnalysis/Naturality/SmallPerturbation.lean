/-
Paths of regular choices of the complex structure and of the path for one embedded diagram.
-/
import Canon.FloerAnalysis.Naturality.System

/-!
# Regular choices of the analytic data

The Floer complex of an embedded diagram is formed with a complex structure `j` on its surface and
a path `J_s` of nearly symmetric almost complex structures.  It remains unchanged under small
perturbations of both, as long as the energy of the discs stays bounded and the discs of index at
most one stay cut out transversally, so that none is born and none dies.  So it is the same for all
choices that a path of such regular choices joins, and the map between them is the identity on the
generators.

## Main definitions

* `FloerAnalysis.AreJoinedByRegularChoices s D J D' J'`: a smooth path of regular choices leads from
  `(D, J)` to `(D', J')`, for one embedded diagram and the `Spin^c` structure `s`.
* `FloerAnalysis.sameGenerators f s h`: the map of complexes `[x, i] ↦ [x, i]`.

Their parts are `FloerAnalysis.HasRegularLowDiscs`, the transversality of the discs of index at
most one, `FloerAnalysis.AgreeUpToStructure` and `FloerAnalysis.DependsSmoothly`.
-/

open scoped Manifold ContDiff Polynomial

open HeegaardFloer

namespace FloerAnalysis

/-- The discs of Maslov index at most one between the tuples of `G`, for the curves `a` and `b`, are
*cut out transversally* by the path `J`. -/
def HasRegularLowDiscs {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
    [Nonempty S] {d : ℕ} (a b : Fin d → Set S) (G : Set (SymmetricProductSpace S d))
    (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)) : Prop :=
  ∀ x ∈ G, ∀ y ∈ G, AreLowDiscsRegular a b J x y

/-- The fields `N p` of endomorphisms on the manifolds `Y p`, read on `Z` through the maps
`F p : Z → Y p`, *depend smoothly* on the parameter `p` in `T` and the point in `A` together. -/
def DependsSmoothly {P E Z : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace Z] [ChartedSpace E Z]
    [IsManifold 𝓘(ℝ, E) ∞ Z] {E' Y : P → Type*} [∀ p, NormedAddCommGroup (E' p)]
    [∀ p, NormedSpace ℝ (E' p)] [∀ p, TopologicalSpace (Y p)] [∀ p, ChartedSpace (E' p) (Y p)]
    (F : ∀ p, Z → Y p)
    (N : ∀ p (y : Y p), TangentSpace 𝓘(ℝ, E' p) y →L[ℝ] TangentSpace 𝓘(ℝ, E' p) y)
    (T : Set P) (A : Set Z) : Prop :=
  ∃ K : P → ∀ z : Z, TangentSpace 𝓘(ℝ, E) z →L[ℝ] TangentSpace 𝓘(ℝ, E) z,
    (∀ p ∈ T, ∀ z ∈ A, ∀ v, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E' p) (F p) z (K p z v) =
      N p (F p z) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E' p) (F p) z v)) ∧
    ContMDiffOn (𝓘(ℝ, P).prod 𝓘(ℝ, E).tangent) 𝓘(ℝ, E).tangent ∞
      (fun q : P × TangentBundle 𝓘(ℝ, E) Z =>
        (⟨q.2.1, K q.1 q.2.1 q.2.2⟩ : TangentBundle 𝓘(ℝ, E) Z))
      (T ×ˢ {v | v.1 ∈ A})

variable {X : BasedThreeManifold}

/-- The diagrams `D` and `E` with analytic data *agree up to the complex structure*: they are one
embedded diagram, with the same marked points, open set and area form.  The identity of the
embedded surface is `h` on points and `F` on unordered tuples. -/
def AgreeUpToStructure (D E : AnalyticDiagram X.orientation) (h : D.Surface ≃ₜ E.Surface)
    (F : D.SymProduct → E.SymProduct) : Prop :=
  IsImageDiagram (Diffeomorph.refl (𝓡 3) X.carrier ∞) D E h ∧ (∀ x, Carries h x (F x)) ∧
    h '' D.marked = E.marked ∧ F ⁻¹' E.nearDiagonal = D.nearDiagonal ∧
    ∀ (p : D.Surface) (v w : ℂ),
      E.metric.inner (h p) (Complex.I * (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) h p v))
          (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) h p w) =
        D.metric.inner p (Complex.I * v) w

/-- The choices `(D, J)` and `(D', J')` of a complex structure and a path for one embedded diagram,
strongly admissible for the `Spin^c` structure `s`, are *joined by regular choices*: a smooth path
of choices `(j_t, J^t)` leads from the one to the other, in which every `J^t` is nearly symmetric
for `j_t`, and at every `t` the discs of index at most one between the generators of `s` are cut out
transversally.  Every choice close enough to a regular one is joined to it
(`FurtherNotions.eventually_areJoinedByRegularChoices`), and joined choices have the same complex
(`FurtherProofs.FloerNaturality.transport_eq_homMk_id_of_joined`).  The diagram `E t` records the
choice at `t`; `h t` and `F t` are the identity of the surface and of the tuples of distinct points.

See more: ozsvath-szabo-holomorphic-disks p.50
Convention: small perturbations of `(j, J)` are strung together to a smooth path; small: the discs of index at most one between generators of `s` stay cut out transversally, so that the complex remains unchanged; strong admissibility bounds their energy; marked points, open set and area form stay; `J^t` is asked to be smooth in `t` and the point together only off the tuples with a repeated point, near which it is `Sym(j_t)`; the ends need not be close, and that close ones are joined is a theorem; transversality is that of generic paths, onto between exponentially decaying smooth sections, which replace Sobolev spaces. -/
def AreJoinedByRegularChoices (s : Manifold.VectorFieldClass (𝓡 3) X.carrier)
    (D : AnalyticDiagram X.orientation) (J : D.StructurePath)
    (D' : AnalyticDiagram X.orientation) (J' : D'.StructurePath) : Prop :=
  D.IsAdmissibleFor Flavour.minus s ∧
  ∃ (E : ℝ → AnalyticDiagram X.orientation) (K : ∀ t, (E t).StructurePath)
    (h : ∀ t, D.Surface ≃ₜ (E t).Surface) (F : ∀ t, D.SymProduct → (E t).SymProduct),
    (⟨E 0, K 0⟩ : (C : AnalyticDiagram X.orientation) × C.StructurePath) = ⟨D, J⟩ ∧
    (⟨E 1, K 1⟩ : (C : AnalyticDiagram X.orientation) × C.StructurePath) = ⟨D', J'⟩ ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, AgreeUpToStructure D (E t) (h t) (F t) ∧
      IsNearlySymmetricPathFor SymmetricProductSpace.mk (E t).nearDiagonal (E t).metric (K t) ∧
      HasRegularLowDiscs (Set.range ∘ (E t).lower) (Set.range ∘ (E t).upper)
        (Subtype.val '' (E t).spinGenerators s) (K t)) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, IsLocalDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (h t) ∧
      IsLocalDiffeomorphOn 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) 𝓘(ℝ, Fin ((E t).genus + 1 - 1) → ℂ) ∞
        (F t) (repeatedTuples D.Surface (D.genus + 1 - 1))ᶜ) ∧
    DependsSmoothly (E := ℂ) (E' := fun _ => ℂ) (Y := fun t => (E t).Surface) (fun t => h t)
      (fun _ _ => Complex.I • ContinuousLinearMap.id ℝ ℂ) (Set.Icc (0 : ℝ) 1) Set.univ ∧
    DependsSmoothly (E := Fin (D.genus + 1 - 1) → ℂ)
      (E' := fun p : ℝ × ℝ => Fin ((E p.1).genus + 1 - 1) → ℂ)
      (Y := fun p => (E p.1).SymProduct) (fun p => F p.1) (fun p => K p.1 p.2)
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) (repeatedTuples D.Surface (D.genus + 1 - 1))ᶜ

/-- The map `[x, i] ↦ [x, i]` between the complexes of two records of one embedded diagram, the
surfaces being identified by `h`.  For choices joined by regular ones it is the map `Φ` of Juhász,
Thurston and Zemke, p. 98, mod 2; that it is a map of complexes is asked where it induces one of
homology. -/
noncomputable def sameGenerators (f : Flavour) (s : Manifold.VectorFieldClass (𝓡 3) X.carrier)
    {D D' : AnalyticDiagram X.orientation} (h : D.Surface ≃ₜ D'.Surface) :
    (↥(D.spinGenerators s) × f.levels →₀ ZMod 2) →ₗ[ZMod 2]
      (↥(D'.spinGenerators s) × f.levels →₀ ZMod 2) :=
  Finsupp.linearCombination (ZMod 2) fun p => ∑ᶠ q, Finsupp.single q
    (pointCoefficient (fun x y => Carries h x.1.1 y.1.1) p.1 q.1 ((p.2 : ℤ) - q.2))

end FloerAnalysis
