/-
The maps of Heegaard Floer homology induced by four-dimensional cobordisms with a Spin^c structure.
-/
import Canon.FloerAnalysis.SpinCFour
import Canon.HeegaardFloer.OneHandleMap
import Canon.Manifold.SurgeryTrace.Link
import Canon.StatementNotions.MoveMaps

/-!
# Maps induced by cobordisms

A cobordism `W` from `Y` to `Y'` with a `Spin^c` structure `s` that restricts to `t` and `t'`
induces a map `HF⁺(Y, t) → HF⁺(Y', t')`.  It is found by cutting `W` into pieces and choosing
diagrams:

* a one-handle makes the connected sum with `S¹ × S²`, and its map adds the upper generator of the
  standard diagram of `S¹ × S²`; a three-handle undoes such a sum, and its map removes the lower
  generator;
* for two-handles along a framed link the map counts the holomorphic triangles, in the class of `s`,
  of a Heegaard triple subordinate to the link;
* Heegaard moves relate the diagrams of the manifolds between two pieces.

The map is the composite of all these maps.

## Main definition

* `FloerAnalysis.IsCobordismMap W s F`: the linear map `F` is induced by `W` and `s`.

The helpers of its definition are in the namespace `FloerAnalysis.IsCobordismMap`.
-/

open scoped Manifold ContDiff Polynomial

open AlgebraicTopology HeegaardFloer Manifold Set

noncomputable section

namespace FloerAnalysis

namespace IsCobordismMap

section SpinC

variable {X X₁ X₂ : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X] {oX : Manifold.Orientation (𝓡∂ 4) X}
  [TopologicalSpace X₁] [ChartedSpace (EuclideanHalfSpace 4) X₁]
  [IsManifold (𝓡∂ 4) ∞ X₁] {oX₁ : Manifold.Orientation (𝓡∂ 4) X₁}
  [TopologicalSpace X₂] [ChartedSpace (EuclideanHalfSpace 4) X₂]
  [IsManifold (𝓡∂ 4) ∞ X₂] {oX₂ : Manifold.Orientation (𝓡∂ 4) X₂}

/-- The integer `l` is the value of the first Chern class of the `Spin^c` structure `s` on the
two-cycle `ζ` of the four-manifold. -/
def HasChernValue (s : SpinCStructure oX) (ζ : singularChain X 2) (l : ℤ) : Prop :=
  singularChainBoundary X 2 ζ = 0 ∧
    ∃ (S : AlmostComplexPair oX) (φ : relativeCocycles ℤ X ℤ (∅ : Set X) 2),
      S.spinC = s ∧ S.IsChernClass (Submodule.Quotient.mk φ) ∧
        l = Finsupp.linearCombination ℤ φ.1 ζ

/-- The pair `S₁` is the pull-back of the pair `S` of the four-manifold to a piece of it that `j`
places there: the differential of `j` is complex linear. -/
def IsPulledBack (j : X₁ → X) (S : AlmostComplexPair oX) (S₁ : AlmostComplexPair oX₁) : Prop :=
  ∀ x v, mfderiv (𝓡∂ 4) (𝓡∂ 4) j x (S₁.J x v) = S.J (j x) (mfderiv (𝓡∂ 4) (𝓡∂ 4) j x v)

/-- The structure `s` restricts to `s₁` and `s₂` on the two pieces that `j₁` and `j₂` place in the
four-manifold. -/
def IsSpinUnion (j₁ : X₁ → X) (j₂ : X₂ → X) (s : SpinCStructure oX) (s₁ : SpinCStructure oX₁)
    (s₂ : SpinCStructure oX₂) : Prop :=
  ∃ (S : AlmostComplexPair oX) (S₁ : AlmostComplexPair oX₁) (S₂ : AlmostComplexPair oX₂),
    S.spinC = s ∧ S₁.spinC = s₁ ∧ S₂.spinC = s₂ ∧ IsPulledBack j₁ S S₁ ∧ IsPulledBack j₂ S S₂

/-- The one-chain `ζ` is the combination `∑ j i • a i` of the closed curves `a i`. -/
def IsCurveSum {d : ℕ} (a : Fin d → Circle → X) (j : Fin d → ℤ) (ζ : singularChain X 1) : Prop :=
  ∃ γ : ∀ i, Path (a i 1) (a i 1), (∀ i r, γ i r = a i (Circle.exp (2 * Real.pi * r))) ∧
    ζ = ∑ i, Finsupp.single (SingularSimplex.ofPath (γ i)) (j i)

/-- The two-cycle `ζ` is a chain on the surface `F` with boundary
`∑ ja i • a i + ∑ jb i • b i + ∑ jc i • c i`, closed by chains in the handlebodies `A`, `B`, `C` in
which the circles of the three families bound. -/
def IsClosedDomain {d : ℕ} (F A B C : Set X) (a b c : Fin d → Circle → X) (ja jb jc : Fin d → ℤ)
    (ζ : singularChain X 2) : Prop :=
  ∃ p ∈ singularChainsIn X F 2, ∃ u ∈ singularChainsIn X A 2, ∃ v ∈ singularChainsIn X B 2,
    ∃ w ∈ singularChainsIn X C 2,
      IsCurveSum a ja (singularChainBoundary X 2 u) ∧
      IsCurveSum b jb (singularChainBoundary X 2 v) ∧
      IsCurveSum c jc (singularChainBoundary X 2 w) ∧
      singularChainBoundary X 2 p = singularChainBoundary X 2 (u + v + w) ∧ ζ = p - (u + v + w)

end SpinC

section Triangles

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} (a b c : Fin d → Circle → S) (z : S)

/-- The holomorphic triangles with corners `x`, `y`, `v` in the classes of Maslov index zero and
multiplicity `n` at `z` that have the property `P`. -/
def triangles (K : ℂ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)
    {x y v : SymmetricProductSpace S d}
    (P : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v → Prop)
    (n : ℤ) : Set C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace S d) :=
  {u | ∃ ψ, P ψ ∧ (∀ μ, IsTriangleIndex (range ∘ a) (range ∘ b) (range ∘ c) ψ μ ↔ μ = 0) ∧
    (∀ k, IsTriangleMultiplicity z ψ k ↔ k = n) ∧ u ∈ triangleModuli 𝓘(ℝ, Fin d → ℂ) K ψ}

/-- The triple is admissible, every triply periodic domain without negative multiplicities being
zero, and `B` and `V` are marked points and an open set for its nearly symmetric structures: `z` and
a point of every region are marked, and the closure of `V` misses the three tori. -/
def AreTriangleData (B : Set S) (V : Set (SymmetricProductSpace S d)) : Prop :=
  (∀ P, IsTriplyPeriodicDomain a b c z P → (∀ p ∈ offTriple a b c, 0 ≤ P p) →
    ∀ p ∈ offTriple a b c, P p = 0) ∧
  z ∈ B ∧ (∀ p ∈ offTriple a b c, (B ∩ connectedComponentIn (offTriple a b c) p).Nonempty) ∧
    Disjoint (closure V) (torus (range ∘ a) ∪ torus (range ∘ b) ∪ torus (range ∘ c))

end Triangles

section Cobordism

variable {M N : BordismB.ClosedOrientedManifold 3}
  {D : AnalyticDiagram M.orientation} {D' : AnalyticDiagram N.orientation}

/-- The triple `(a, b, c, z)` on a surface, which `ι` places on the boundary of the handlebody `U`
of `b`, is subordinate to the framed link `T` in `U`: disjoint annuli off the open tubes join the
longitudes given by the framings to circles of `c`, each of these meets a circle of `b`, the
meridian, in one point; the circles of `b` that are no meridians bound discs off the tubes, and the
other circles of `c` are small translates of them. -/
def IsSubordinate {S X : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
    [TopologicalSpace X] {r d : ℕ} (U : Set X)
    (T : Fin r → Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ×
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → X)
    (ι : S → X) (a b c : Fin d → Circle → S) (z : S) : Prop :=
  IsTwoHandleTriple a b c z r ∧ ∃ (m k : Fin r → Fin d) (A : Fin r × unitInterval × Circle → X),
    Function.Injective m ∧ Continuous A ∧ Function.Injective A ∧
    (∀ q, A q ∈ U ∧ ∀ a p, T a p = A q → ‖(p.2 : EuclideanSpace ℝ (Fin 2))‖ = 1) ∧
    (∀ a, (range (b (m a)) ∩ range (c (k a))).ncard = 1 ∧
      range (fun u => A (a, 0, u)) =
        T a '' {p | (p.2 : EuclideanSpace ℝ (Fin 2)) = EuclideanSpace.single 0 1} ∧
      range (fun u => A (a, 1, u)) = range (ι ∘ c (k a))) ∧
    ∀ i ∉ range m, ∃ E : C(Metric.closedBall (0 : ℂ) 1, X),
      (∀ (p : Metric.closedBall (0 : ℂ) 1) (u : Circle), (p : ℂ) = u → E p = ι (b i u)) ∧
        ∀ p, E p ∈ U ∧ ∀ a, E p ∉ range (T a)

/-- The circles `g` on the surface `S'`, read on the surface `S` through the diffeomorphism `e`. -/
def pull {S S' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [TopologicalSpace S']
    [ChartedSpace ℂ S'] {d d' : ℕ} (e : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S') (h : d = d')
    (g : Fin d' → Circle → S') : Fin d → Circle → S :=
  fun i u => e.symm (g (Fin.cast h i) u)

/-- The diagrams `D` of the top of the cylinder `c` and `D'` of the outgoing end have the same
surface in `W`, with one complex structure, one basepoint and one lower handlebody. -/
def IsCommonSurface (W : BordismB M N) (c : M.carrier × unitInterval → W.carrier)
    (e : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D'.Surface) : Prop :=
  MDifferentiable 𝓘(ℂ) 𝓘(ℂ) e ∧ e D.basepoint = D'.basepoint ∧
    (∀ p, W.outEnd (D'.inclusion (e p)) = c (D.inclusion p, 1)) ∧
    W.outEnd '' D'.lowerBody = (fun x => c (x, 1)) '' D.lowerBody

/-- The class `ψ` of triangles belongs to the structure `s` of `W`: on the two-cycle of each triply
periodic domain the first Chern class of `s` has the value that `ψ` gives. -/
def IsOfClass {W : BordismB M N} (s : SpinCStructure W.orientation)
    (c : M.carrier × unitInterval → W.carrier) (D : AnalyticDiagram M.orientation)
    (D' : AnalyticDiagram N.orientation) (g : Fin (D.genus + 1 - 1) → Circle → D.Surface)
    {x y v : D.SymProduct} (ψ : TriangleClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      (torus (range ∘ g)) x y v) : Prop :=
  let ι : D.Surface → W.carrier := fun p => c (D.inclusion p, 1)
  ∀ (P : D.Surface → ℤ) (ja jb jc l ζ),
    HasPeriodicBoundary D.lower D.upper g D.basepoint P ja jb jc →
    HasTriangleChernPairing D.basepoint ψ P l →
    IsClosedDomain (range ι) ((fun x => c (x, 1)) '' D.lowerBody)
      ((fun x => c (x, 1)) '' D.upperBody) (W.outEnd '' D'.upperBody)
      (fun i => ι ∘ D.lower i) (fun i => ι ∘ D.upper i) (fun i => ι ∘ g i) ja jb jc ζ →
    HasChernValue s ζ l

/-- The structure `s` of `W` restricts to `t` and `t'`. -/
def HasEnds {W : BordismB M N} (s : SpinCStructure W.orientation)
    (t : Manifold.VectorFieldClass (𝓡 3) M.carrier)
    (t' : Manifold.VectorFieldClass (𝓡 3) N.carrier) : Prop :=
  RestrictsTo M.orientation W.inEnd s t ∧ RestrictsTo N.orientation W.outEnd s t'

/-- No other structure than `s` restricts to `t` and `t'` with the same values of the first Chern
class on two-cycles. -/
def IsDetermined {W : BordismB M N} (s : SpinCStructure W.orientation)
    (t : Manifold.VectorFieldClass (𝓡 3) M.carrier)
    (t' : Manifold.VectorFieldClass (𝓡 3) N.carrier) : Prop :=
  ∀ s', HasEnds s' t t' → (∀ ζ l, HasChernValue s ζ l → HasChernValue s' ζ l) → s' = s

end Cobordism

variable {X X' : BasedThreeManifold} {t : X.SpinClass} {t' : X'.SpinClass}
  {n : FloerVertex X .plus t} {n' : FloerVertex X' .plus t'}

/-- The map `F` counts triangles: for generic almost complex structures it is induced by the number
modulo two of the triangles of `(α, β, g)`, with the lower circles `α` and the upper circles `β` of
the diagram of `n`, from `x` and the top generator `θ` of `(β, g)` to `y`, in the classes with the
property `P`. -/
def IsTriangleCount (e : n.diagram.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ n'.diagram.Surface)
    (g : Fin (n.diagram.genus + 1 - 1) → Circle → n.diagram.Surface)
    (P : ∀ {x y v : n.diagram.SymProduct}, TriangleClass (torus (range ∘ n.diagram.lower))
      (torus (range ∘ n.diagram.upper)) (torus (range ∘ g)) x y v → Prop)
    (F : n.floerGroup →ₗ[(ZMod 2)[X]] n'.floerGroup) : Prop :=
  ∃ (θ : n.diagram.SymProduct) (B : Set n.diagram.Surface) (V : Set n.diagram.SymProduct)
    (η : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
      fun p : n.diagram.Surface => TangentSpace 𝓘(ℝ, ℂ) p)
    (J₁ : n.diagram.StructurePath)
    (h : ∃ J, IsNearlySymmetric (range ∘ n.diagram.upper) (range ∘ g) B V η J),
    IsTopIntersectionPoint (range ∘ n.diagram.upper) (range ∘ g) n.diagram.basepoint θ ∧
    AreTriangleData n.diagram.lower n.diagram.upper g n.diagram.basepoint B V ∧
    IntertwinesPaths e J₁ n'.path ∧
    HoldsForGenericPath h fun J₂ => HoldsForGenericTriangleFamily (range ∘ n.diagram.lower)
      (range ∘ n.diagram.upper) (range ∘ g) B V η n.path J₂ J₁ fun K =>
        let T := fun (x : n.diagram.spinGenerators t) (y : n'.diagram.spinGenerators t') k =>
          {u | ∃ v, Carries e v y.1.1 ∧ u ∈ triangles n.diagram.lower n.diagram.upper g
            n.diagram.basepoint K (P (x := x.1.1) (y := θ) (v := v)) k}
        (∀ x y k, (T x y k).Finite) ∧
          InducesOnHomology (levelMap (fun x y k => ((T x y k).ncard : ZMod 2)) Flavour.plus.levels) F

/-- The map `F` is that of two-handles: `W` is the trace of the surgery along a framed link `T` and
the diagrams of `n` and `n'` are two of the three of a Heegaard triple subordinate to the link,
having one surface and the same lower circles; and `F` counts the triangles in the classes that
belong to `s`. -/
def IsTwoHandleMap (W : BordismB X.toClosedOrientedManifold X'.toClosedOrientedManifold)
    (s : SpinCStructure W.orientation) (F : n.floerGroup →ₗ[(ZMod 2)[X]] n'.floerGroup) : Prop :=
  ∃ (r : ℕ) (T : Fin r → FramedSphere.Embedding X.orientation 1 2)
    (c : X.carrier × unitInterval → W.carrier) (h : Fin r → _ → W.carrier)
    (e : n.diagram.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ n'.diagram.Surface)
    (hd : n.diagram.genus + 1 - 1 = n'.diagram.genus + 1 - 1),
    let g : Fin (n.diagram.genus + 1 - 1) → Circle → n.diagram.Surface := pull e hd n'.diagram.upper
    FramedSphere.IsLinkTraceWith T X'.orientation W.orientation (Sum.elim W.inEnd W.outEnd) c h ∧
    IsCommonSurface W c e ∧ HasSameLowerHalf n.diagram n'.diagram e ∧
    (∀ a, range (T a).toFun ⊆ n.diagram.upperBody \ n.diagram.lowerBody) ∧
    IsSubordinate n.diagram.upperBody (fun a => (T a).toFun) n.diagram.inclusion n.diagram.lower
      n.diagram.upper g n.diagram.basepoint ∧
    IsDetermined s t t' ∧ IsTriangleCount e g (IsOfClass s c n.diagram n'.diagram g) F

end IsCobordismMap

open IsCobordismMap in
/-- The linear map `F` of plus homologies over the field with two elements is *induced by the
cobordism* `W` with the `Spin^c` structure `s`: it is the map of a Heegaard move in a cylinder, of a
one-handle, of the two-handles of a framed link or of a three-handle, or `W` is glued from two
cobordisms, `s` is the only structure with the given restrictions to them, and `F` is the composite
of maps that they induce.

See more: hendricks-manolescu-involutive-heegaard-floer p.24 ; hendricks-manolescu-involutive-heegaard-floer p.25
Convention: coefficients `𝔽₂` and `HF⁺` alone; the path between the basepoints is free, as on p.24; handles come in any order, two-handles in several steps where one would not determine `s`; between two pieces the diagram has positive genus, and between torsion ends the structure is torsion, which uniqueness of `s` implies. -/
inductive IsCobordismMap : ∀ {X X' : BasedThreeManifold}
    (W : BordismB X.toClosedOrientedManifold X'.toClosedOrientedManifold)
    (_ : SpinCStructure W.orientation) {t : X.SpinClass} {t' : X'.SpinClass}
    {n : FloerVertex X .plus t} {n' : FloerVertex X' .plus t'}
    (_ : n.floerGroup →ₗ[(ZMod 2)[X]] n'.floerGroup), Prop
  /-- A Heegaard move. -/
  | move {X : BasedThreeManifold} {t : X.SpinClass} {n n' : FloerVertex X .plus t}
      {s : SpinCStructure (BordismB.cylinder X.toClosedOrientedManifold).orientation}
      {M : Set (n.floerGroup →ₗ[(ZMod 2)[X]] n'.floerGroup)}
      (hs : HasEnds s t t) (hM : StatementNotions.IsMoveMaps n n' M) {F} (hF : F ∈ M) :
      IsCobordismMap (BordismB.cylinder X.toClosedOrientedManifold) s F
  /-- A handle of index one or three, or the two-handles of a framed link. -/
  | handle {X X' : BasedThreeManifold}
      {W : BordismB X.toClosedOrientedManifold X'.toClosedOrientedManifold}
      {s : SpinCStructure W.orientation} {t : X.SpinClass} {t' : X'.SpinClass}
      {n : FloerVertex X .plus t} {n' : FloerVertex X' .plus t'}
      {F : n.floerGroup →ₗ[(ZMod 2)[X]] n'.floerGroup} (hs : HasEnds s t t')
      (hF : IsOneHandleMap W n n' F ∨ IsTwoHandleMap W s F ∨ IsThreeHandleMap W n n' F) :
      IsCobordismMap W s F
  /-- Two cobordisms that are glued. -/
  | comp {X P X' : BasedThreeManifold}
      {W₁ : BordismB X.toClosedOrientedManifold P.toClosedOrientedManifold}
      {W₂ : BordismB P.toClosedOrientedManifold X'.toClosedOrientedManifold}
      {W : BordismB X.toClosedOrientedManifold X'.toClosedOrientedManifold} {j₁ j₂}
      {s : SpinCStructure W.orientation} {s₁ : SpinCStructure W₁.orientation}
      {s₂ : SpinCStructure W₂.orientation} {t : X.SpinClass} {u : P.SpinClass} {t' : X'.SpinClass}
      {n : FloerVertex X .plus t} {p : FloerVertex P .plus u} {n' : FloerVertex X' .plus t'}
      {F₁ : n.floerGroup →ₗ[(ZMod 2)[X]] p.floerGroup}
      {F₂ : p.floerGroup →ₗ[(ZMod 2)[X]] n'.floerGroup}
      (hW : BordismB.IsGluing W₁ W₂ W j₁ j₂) (hs : ∀ s', s' = s ↔ IsSpinUnion j₁ j₂ s' s₁ s₂)
      (hp : 0 < p.diagram.genus)
      (hu : HasTorsionChernClass X.orientation t → HasTorsionChernClass X'.orientation t' →
        HasTorsionChernClass P.orientation u)
      (h₁ : IsCobordismMap W₁ s₁ F₁) (h₂ : IsCobordismMap W₂ s₂ F₂) : IsCobordismMap W s (F₂ ∘ₗ F₁)

end FloerAnalysis
