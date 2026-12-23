import Canon.AlgebraicTopology.InstantonFloer.Singular.Reduced
import Canon.AlgebraicTopology.InstantonFloer.Cobordism.Map

open Set TensorProduct AlgebraicTopology
open scoped Manifold ContDiff

namespace InstantonFloer

/-- A preferred generator `u₀` of `I^♯(U₀) ≅ ℤ`: an element `u₀` of the abelian group `G` for which
`n ↦ n • u₀` is an isomorphism `ℤ ≅ G`, fixing one of the two identifications `I^♯(U₀) = ℤ`
(`u₀ ↦ 1`).
See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, p. 113, unnumbered.
Catalogue: qt-def-preferred-generator-of-i-u0. -/
structure PreferredGenerator (G : Type*) [AddCommGroup G] where
  /-- The generator `u₀`. -/
  u₀ : G
  /-- `n ↦ n • u₀` is a bijection `ℤ → G`. -/
  bijective_zsmul : Function.Bijective fun n : ℤ => n • u₀

/-- The `ℤ/4` grading of `I^♯(U₀)` declared by convention: the copy `ℤ u₀` of `ℤ` sits in grading
`0 mod 4`, every other graded piece is zero.
See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, p. 113, unnumbered.
Catalogue: qt-def-preferred-generator-of-i-u0. -/
def PreferredGenerator.grading {G : Type*} [AddCommGroup G] (P : PreferredGenerator G)
    (k : ZMod 4) : AddSubgroup G :=
  if k = 0 then AddSubgroup.zmultiples P.u₀ else ⊥

/-- The torus with a hole, the piece replacing a disc of the cylinder in the connected sum with a
standard torus: `S¹ × S¹ ⊆ ℂ²` minus the open disc of points at distance `< 1/2` from `(1, 1)`.
This is one piece of the cobordism that defines the operator `σ` of the page, not the operator.
See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, §8.3, unnumbered, formula (56).
Catalogue: qt-con-degree-2-basepoint-operator-on-instanton-homology. -/
def torusWithHole : Set (Circle × Circle) :=
  {x | 1 / 4 ≤ ‖(x.1 : ℂ) - 1‖ ^ 2 + ‖(x.2 : ℂ) - 1‖ ^ 2}

/-- The standard model `B` of the pair `(B⁴, B⁴ ∩ S)` of the connected sum of the cylinder with a
standard torus: in the slice `x₃ = 0` of the closed unit ball of `ℝ⁴`, the flat disc `x₂ = 0` (the
trace of `K × [0, 1]`, with coordinates `x₀` along `K`, `x₁` along `[0, 1]`) with the two discs of
radius `1/4` about `(±1/2, 0)` removed, together with the unknotted handle joining them: the upper
half (`x₂ ≥ 0`) of the torus of radii `1/2`, `1/4` about the `x₁`-axis,
`(x₀² + x₁² + x₂² + 3/16)² = x₀² + x₂²`. Its boundary circle is the equator of the flat disc on the
sphere.
See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, §8.3, unnumbered, formula (56).
Catalogue: qt-con-degree-2-basepoint-operator-on-instanton-homology. -/
def standardTorusPiece : Set (EuclideanSpace ℝ (Fin 4)) :=
  Metric.closedBall 0 1 ∩ {x | x 3 = 0 ∧ (x 2 = 0 ∧ 1 / 16 ≤ (|x 0| - 1 / 2) ^ 2 + x 1 ^ 2 ∨
    0 ≤ x 2 ∧ (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + 3 / 16) ^ 2 = x 0 ^ 2 + x 2 ^ 2)}

/-- The cobordism `S` from `K` to `K` of the basepoint operator at the marked point `p ∈ K`: a
morphism of `link*^` from `X` to itself whose underlying `W` is the cylinder `Y × [0, 1]` and whose
surface is the product `K × [0, 1]` off a 4-ball around `(p, 1/2)`; a homeomorphism of pairs
carries the ball and the surface in it onto the closed unit ball of `ℝ⁴` and the standard model
`standardTorusPiece` (the connected sum of the cylinder with a standard torus at `(p, 1/2)`). The
`I^♮`-orientation `λ` of `S` is part of the data; it is not determined here by the orientation of
`K` at `p`.
As for the cylinder of the page (p. 115), the based arc and its normal field are the product
ones, `x × [0, 1]` and `(v, 0)` (`cyl_arc`, `cyl_normal`, in the form of
`BasedLinkCobordism.IsCylinder`), the ball misses the arc and the two ends (`disjoint_range_arc`,
`disjoint_range_incl`), and in the chart of the ball the product `K × [0, 1]` is the plane
`x₂ = x₃ = 0` (`mem_product_iff`). The arc and normal are the product ones and miss the ball;
hence the structure is empty at `p = X.basepoint`, a case the page does not treat apart. A marked
point on the meridian component of `H` (the proof of Lemma 8.6, p. 115) is not expressible, since
`p : X.link`.
This is not yet the cobordism of the page, which has neither a based arc nor a label: it joins links
of the unreduced groups `I^♯`, and the orientation of `K` at `p` gives it an `I`-orientation.
See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, §8.3, unnumbered, formula (56).
Catalogue: qt-con-degree-2-basepoint-operator-on-instanton-homology. -/
structure TorusStabilizedCylinder (L : INatOrientationData) (X : OrientedBasedLink) (p : X.link)
    extends OrientedBasedLinkCobordism L X X where
  /-- The product structure `W ≅ Y × [0, 1]`. -/
  cyl : W ≃ₘ⟮𝓡∂ (3 + 1), (𝓡 3).prod (𝓡∂ 1)⟯ X.Y × Icc (0 : ℝ) 1
  isCylinder : Cobordism.IsCylinder toOrientedCobordism cyl
  /-- The arc `γ` is the product arc `x × [0, 1]`. -/
  cyl_arc : ∀ t, cyl (arc t) = (X.basepoint, t)
  /-- The normal field along `γ` is the constant product field `(v, 0)`. -/
  cyl_normal : ∀ t, mfderiv (𝓡∂ (3 + 1)) ((𝓡 3).prod (𝓡∂ 1)) cyl (arc t) (normal t) =
    ((X.normal, 0) : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 1))
  /-- The 4-ball in which the torus is summed in. -/
  ball : Set W
  /-- The identification of the ball with the closed unit ball of `ℝ⁴`. -/
  ballHomeo : ball ≃ₜ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1
  disjoint_range_arc : Disjoint ball (range arc)
  disjoint_range_incl : Disjoint ball (range incl)
  mem_interior_ball : cyl.symm ((p : X.Y), ⟨1 / 2, by norm_num, by norm_num⟩) ∈ interior ball
  image_surface_diff : cyl '' (surface \ ball) = X.link ×ˢ univ \ cyl '' ball
  /-- In the ball the surface is the standard model:
  `(ball, S ∩ ball) ≅ (B⁴, standardTorusPiece)`. -/
  mem_surface_iff : ∀ x : ball, (x : W) ∈ surface ↔ (ballHomeo x : EuclideanSpace ℝ (Fin 4)) ∈
    standardTorusPiece
  /-- In the ball the product `K × [0, 1]` is the flat plane `x₂ = x₃ = 0` of the chart. -/
  mem_product_iff : ∀ x : ball, cyl x ∈ X.link ×ˢ univ ↔
    (ballHomeo x : EuclideanSpace ℝ (Fin 4)) 2 = 0 ∧ (ballHomeo x : EuclideanSpace ℝ (Fin 4)) 3 = 0

variable {I : SingularFloerData}

/-- The basepoint operator `σ = I^♮(S) : I^♮(X) → I^♮(X)` of the torus-stabilised cylinder `S` at
the marked point `p`, for the lifted functor `Φ : link*^ → group`; on `X = K ⊔ U` with basepoint on
`U` it is `σ : I^♯(K) → I^♯(K)`. `σ` is indexed by the `I^♮`-orientation `λ` of `S`
(`S.iOrientation`), which fixes its sign (`-λ` gives `-σ`); the orientation of `K` at `p` does not
enter.
This is not yet the operator of the page, which acts on the unreduced group `I^♯(K)` of a link of
`ℝ³`: here the group is the reduced one of a based link, and `Φ` is any functor with the properties
of the lifted one. For the unreduced groups `SingularInstanton.unreducedHomology` and their maps
`SingularInstanton.cobordismMap` the operator is not defined in this library, and the values
`σ v₊ = 2 v₋` and `σ v₋ = 0` of the page are not proved.
See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, §8.3, unnumbered, formula (56).
Catalogue: qt-con-degree-2-basepoint-operator-on-instanton-homology. -/
def basepointOperator {J : SingularInstantonFunctorW I} {F : NaturalData}
    {L : INatOrientationData} (Φ : ReducedInstantonFunctorHat J F L) {X : OrientedBasedLink}
    {p : X.link} (S : TorusStabilizedCylinder L X p) :
    (J.naturalObj F X.1).as ⟶ (J.naturalObj F X.1).as :=
  Φ.map S.toOrientedBasedLinkCobordism

/-- The standard model `B` of the pair `(B⁴, B⁴ ∩ S)` of a saddle (band) cobordism: in the slice
`x₃ = 0` of the closed unit ball of `ℝ⁴`, with `x₁` along `[0, 1]` and `x₀`, `x₂`, `x₃` in `Y`, the
saddle `x₁ = x₀² - x₂²`. Its slices `x₁ = t` are the two arcs `x₂ = ±√(x₀² - t)` for `t < 0`, the
cross `x₀ = ±x₂` for `t = 0` and the two arcs `x₀ = ±√(x₂² + t)` for `t > 0`: the band move.
See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, §8.4, unnumbered.
Catalogue: qt-con-frobenius-algebra-comultiplication-and-multiplication-from-p. -/
def standardSaddle : Set (EuclideanSpace ℝ (Fin 4)) :=
  Metric.closedBall 0 1 ∩ {x | x 3 = 0 ∧ x 1 = x 0 ^ 2 - x 2 ^ 2}

/-- A saddle cobordism from `K₁` to `K₀`: a morphism of `link*^` from `X₁` to `X₀` whose underlying
`W` is the cylinder `Y₁ × [0, 1]`, the outgoing end `Y₀` being identified with `Y₁` by an
orientation-preserving diffeomorphism `e`. A 4-ball in the interior of `W` is fixed; off it the
surface is `K₁ × [0, 1/2] ∪ e(K₀) × [1/2, 1]`, and a homeomorphism of pairs carries the ball and the
surface in it onto the closed unit ball of `ℝ⁴` and the standard saddle `standardSaddle`. The chart
is tied to the cylinder's `[0, 1]` coordinate: the height of a point of the ball is `1/2 + x₁/4`
(`height_eq`), so the ball spans the heights `[1/4, 3/4]`, the slices `x₁ = t` of the saddle are the
levels of `S`, and its critical point sits at height `1/2`. `S` is the trace of one band move from
`K₁` to `e(K₀)`; births, deaths and the product cylinder are not saddle cobordisms.
The pairs of pants of the page are oriented surfaces, with boundary `K₀ - K₁`, and this orientation
gives their `I`-orientation. Here the surface is oriented along the arc alone, so it may have no
orientation, and the label `λ` is any.
See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, §8.4, unnumbered.
Catalogue: qt-con-frobenius-algebra-comultiplication-and-multiplication-from-p. -/
structure BandSaddleCobordism (L : INatOrientationData) (X₁ X₀ : OrientedBasedLink)
    extends OrientedBasedLinkCobordism L X₁ X₀ where
  /-- The identification `e : Y₀ ≅ Y₁` of the outgoing end with the incoming one. -/
  ends : X₀.Y ≃ₘ⟮𝓡 3, 𝓡 3⟯ X₁.Y
  isPreserving_ends : X₀.orientation.IsPreserving X₁.orientation ends
  /-- The product structure `W ≅ Y₁ × [0, 1]`. -/
  cyl : W ≃ₘ⟮𝓡∂ (3 + 1), (𝓡 3).prod (𝓡∂ 1)⟯ X₁.Y × Icc (0 : ℝ) 1
  cyl_incl_inl : ∀ y, cyl (incl (.inl y)) = (y, ⊥)
  cyl_incl_inr : ∀ y, cyl (incl (.inr y)) = (ends y, ⊤)
  /-- The 4-ball in which the band is attached. -/
  ball : Set W
  /-- The identification of the ball with the closed unit ball of `ℝ⁴`. -/
  ballHomeo : ball ≃ₜ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1
  disjoint_range_incl : Disjoint ball (range incl)
  image_surface_diff : cyl '' (surface \ ball) =
    (X₁.link ×ˢ {t : Icc (0 : ℝ) 1 | (t : ℝ) ≤ 1 / 2} ∪
      (ends '' X₀.link) ×ˢ {t : Icc (0 : ℝ) 1 | 1 / 2 ≤ (t : ℝ)}) \ cyl '' ball
  /-- In the ball the surface is the standard saddle: `(ball, S ∩ ball) ≅ (B⁴, standardSaddle)`. -/
  mem_surface_iff : ∀ x : ball, (x : W) ∈ surface ↔ (ballHomeo x : EuclideanSpace ℝ (Fin 4)) ∈
    standardSaddle
  /-- The chart's `x₁` is the cylinder's height: a point of the ball lies at height `1/2 + x₁/4`. -/
  height_eq : ∀ x : ball, ((cyl x).2 : ℝ) = 1 / 2 + (ballHomeo x : EuclideanSpace ℝ (Fin 4)) 1 / 4

/-- The split pair of pants `Π : K₁ → K₂` (`U₁ → U₂` in the source): a saddle cobordism whose band
splits one component into two, so `K₂` has one component more than `K₁`. The orientation of the
page's surface, with boundary `U₂ - U₁`, is missing here as in `BandSaddleCobordism`.
See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, §8.4, unnumbered.
Catalogue: qt-con-frobenius-algebra-comultiplication-and-multiplication-from-p. -/
structure SplitPants (L : INatOrientationData) (X₁ X₂ : OrientedBasedLink)
    extends BandSaddleCobordism L X₁ X₂ where
  card_connectedComponents :
    Nat.card (ConnectedComponents X₂.link) = Nat.card (ConnectedComponents X₁.link) + 1

/-- The merge pair of pants `q : K₂ → K₁` (`U₂ → U₁` in the source): a saddle cobordism whose band
merges two components into one, so `K₂` has one component more than `K₁`. The orientation of the
page's surface, with boundary `U₁ - U₂`, is missing here as in `BandSaddleCobordism`.
See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, §8.4, unnumbered.
Catalogue: qt-con-frobenius-algebra-comultiplication-and-multiplication-from-p. -/
structure MergePants (L : INatOrientationData) (X₂ X₁ : OrientedBasedLink)
    extends BandSaddleCobordism L X₂ X₁ where
  card_connectedComponents :
    Nat.card (ConnectedComponents X₂.link) = Nat.card (ConnectedComponents X₁.link) + 1

section PantsMaps

variable {J : SingularInstantonFunctorW I} {F : NaturalData} {L : INatOrientationData}
  {X₁ X₂ : OrientedBasedLink} {V : Type} [AddCommGroup V]

/-- The comultiplication `Δ : V → V ⊗ V`: the map `I^♮(Π) : I^♮(X₁) → I^♮(X₂)` of the split pants
`Π` for the lifted functor `Φ` (as a `ℤ`-linear map), read through `Φ₁ : V ≅ I^♮(X₁)` and
`Φ₂ : V ⊗ V ≅ I^♮(X₂)`: `Δ = Φ₂⁻¹ ∘ I^♮(Π) ∘ Φ₁`. In the source `X₁`, `X₂` are `U₁`, `U₂` with
the stabilising unknot (`I^♯(Uₙ) = I^♮(Uₙ ⊔ U)`) and `Φ₁`, `Φ₂` are those of Corollary 8.5.
Here these are not fixed: `V` is any group, `Φ₁` and `Φ₂` are any isomorphisms, `X₁` and `X₂` are
the ends of any split pants, and `Φ` is any functor with the properties of the lifted one on the
reduced groups. So this is not yet the comultiplication of the page, and its values are not proved.
See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, §8.4, unnumbered.
Catalogue: qt-con-frobenius-algebra-comultiplication-and-multiplication-from-p. -/
def pantsComultiplication (Φ : ReducedInstantonFunctorHat J F L) (P : SplitPants L X₁ X₂)
    (Φ₁ : V ≃ₗ[ℤ] (J.naturalObj F X₁.1).as) (Φ₂ : V ⊗[ℤ] V ≃ₗ[ℤ] (J.naturalObj F X₂.1).as) :
    V →ₗ[ℤ] V ⊗[ℤ] V :=
  Φ₂.symm.toLinearMap ∘ₗ (Φ.map P.toOrientedBasedLinkCobordism).hom.toIntLinearMap ∘ₗ
    Φ₁.toLinearMap

/-- The multiplication `∇ : V ⊗ V → V`: the map `I^♮(q) : I^♮(X₂) → I^♮(X₁)` of the merge pants
`q` for the lifted functor `Φ` (as a `ℤ`-linear map), read through `Φ₁`, `Φ₂`:
`∇ = Φ₁⁻¹ ∘ I^♮(q) ∘ Φ₂`. As in `pantsComultiplication` the group `V`, the isomorphisms `Φ₁` and
`Φ₂`, the links and the functor are any, so this is not yet the multiplication of the page, and its
values are not proved.
See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, §8.4, unnumbered.
Catalogue: qt-con-frobenius-algebra-comultiplication-and-multiplication-from-p. -/
def pantsMultiplication (Φ : ReducedInstantonFunctorHat J F L) (Q : MergePants L X₂ X₁)
    (Φ₁ : V ≃ₗ[ℤ] (J.naturalObj F X₁.1).as) (Φ₂ : V ⊗[ℤ] V ≃ₗ[ℤ] (J.naturalObj F X₂.1).as) :
    V ⊗[ℤ] V →ₗ[ℤ] V :=
  Φ₁.symm.toLinearMap ∘ₗ (Φ.map Q.toOrientedBasedLinkCobordism).hom.toIntLinearMap ∘ₗ
    Φ₂.toLinearMap

end PantsMaps

section Gluing

variable {Y Y₁ Y₀ Y₁' Y₀' : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [TopologicalSpace Y₁] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y₁]
  [IsManifold (𝓡 3) ∞ Y₁] [TopologicalSpace Y₀] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y₀]
  [IsManifold (𝓡 3) ∞ Y₀] [TopologicalSpace Y₁'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y₁']
  [IsManifold (𝓡 3) ∞ Y₁'] [TopologicalSpace Y₀'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y₀']
  [IsManifold (𝓡 3) ∞ Y₀']

/-- Self-gluing: `(W*, S*, P*)` (`c'`, `S'`, `Q'`) is `(W, S, P)` (`c`, `S`, `Q`) with the incoming
boundary component `Y_{1,r} = Y` glued to the outgoing one `Y_{0,s} = Y`. `c` runs from
`Y₁* ⊔ Y` to `Y₀* ⊔ Y` and `c'` from `Y₁*` to `Y₀*`, the remaining components, with the same
orientations, and `Y` carries the same orientation at both ends. The gluing map `g : W → W*` is a
smooth orientation-preserving quotient map identifying exactly `incl(inl(inr y))` with
`incl(inr(inr y))` and restricting to the ends of `c'` on `Y₁*`, `Y₀*`. The link meets the two
copies of `Y` in the same set, and `S* = g(S)`. The bundle data is recorded off the surface, as
`SO(3)` bundles `Q → W ∖ S`, `Q' → W* ∖ S*`, and is compatible: a continuous equivariant bundle map
`Q → Q'` over `g`, so `P` on the two copies of `Y` is identified in `P*`.
See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, §5.2, unnumbered.
Catalogue: qt-con-gluing-an-outgoing-boundary-component-of-a-cobordism-to-an-i. -/
def OrientedCobordism.IsSelfGluing {o₁ : HQFT.ManifoldOrientation (𝓡 3) (Y₁' ⊕ Y)}
    {o₀ : HQFT.ManifoldOrientation (𝓡 3) (Y₀' ⊕ Y)} {o₁' : HQFT.ManifoldOrientation (𝓡 3) Y₁'}
    {o₀' : HQFT.ManifoldOrientation (𝓡 3) Y₀'} (c : OrientedCobordism 3 o₁ o₀)
    (c' : OrientedCobordism 3 o₁' o₀') (g : C(c.W, c'.W)) (S : Set c.W) (S' : Set c'.W)
    (Q : SO3Bundle ↥Sᶜ) (Q' : SO3Bundle ↥S'ᶜ) : Prop :=
  (∀ y, o₁.sign (.inl y) = o₁'.sign y) ∧ (∀ y, o₀.sign (.inl y) = o₀'.sign y) ∧
    (∀ y, o₁.sign (.inr y) = o₀.sign (.inr y)) ∧
    Topology.IsQuotientMap g ∧ ContMDiff (𝓡∂ (3 + 1)) (𝓡∂ (3 + 1)) ∞ g ∧
    c.orientation.IsPreserving c'.orientation g ∧
    (∀ a b, g a = g b ↔ a = b ∨ ∃ y, a = c.incl (.inl (.inr y)) ∧ b = c.incl (.inr (.inr y)) ∨
      a = c.incl (.inr (.inr y)) ∧ b = c.incl (.inl (.inr y))) ∧
    (∀ y, g (c.incl (.inl (.inl y))) = c'.incl (.inl y)) ∧
    (∀ y, g (c.incl (.inr (.inl y))) = c'.incl (.inr y)) ∧
    (∀ y, c.incl (.inl (.inr y)) ∈ S ↔ c.incl (.inr (.inr y)) ∈ S) ∧ S' = g '' S ∧
    ∃ J : Q.E → Q'.E, Continuous J ∧ (∀ q, (Q'.proj (J q) : c'.W) = g (Q.proj q)) ∧
      ∀ (k : SO3) q, J (MulOpposite.op k • q) = MulOpposite.op k • J q

/-- `φ ≤ H¹(W; ℤ/2)`, the pullback of `φ* ≤ H¹(W*; ℤ/2)` under the gluing map `g : W → W*` of
`OrientedCobordism.IsSelfGluing` (`H¹(-; ℤ/2) = Hom(H₁(-), ℤ/2)`, pullback by precomposition with
`H₁(g)`).
See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, §5.2, unnumbered.
Catalogue: qt-con-gluing-an-outgoing-boundary-component-of-a-cobordism-to-an-i. -/
noncomputable def selfGluingPhi {W W' : Type} [TopologicalSpace W] [TopologicalSpace W']
    (g : C(W, W'))
    (φ : AddSubgroup (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of W') →+ ZMod 2)) :
    AddSubgroup (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of W) →+ ZMod 2) :=
  Cobordism.restrictPhi g φ

end Gluing

end InstantonFloer
