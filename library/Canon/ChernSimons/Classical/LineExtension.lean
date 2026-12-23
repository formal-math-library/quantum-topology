/-
Extensions of the Chern–Simons lines to surfaces with rigidified boundary.
-/
import Canon.ChernSimons.Classical.DisjointUnion
import Canon.ChernSimons.Classical.Operations
import Canon.FurtherTheory.InvariantLine
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.InnerProductSpace.LinearMap

/-!
# Extensions of the Chern–Simons lines to bordered fields

The Chern–Simons lines of connections on closed oriented surfaces extend to bordered fields as
Hermitian lines that are multiplicative on disjoint unions, conjugate under reversal of the
orientation and glue along circles. For a simply connected group they are Freed's lines of invariant
sections, which depend smoothly on the connection and on the trivialisation of the boundary.

## Main definitions

* `ComplementaryLemmas.ChernSimonsLine.Agrees`: the two descriptions of the line of a closed surface, by
  classifying maps and by invariant sections.
* `ChernSimons.LineExtension`: such an extension, with its structure maps and their laws.
-/

open Bundle MulOpposite ChernSimons FurtherTheory.BorderedField FurtherTheory.WessZuminoWitten
open scoped Manifold ContDiff

noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [IsTopologicalGroup G]
  {EG BG : Type} [TopologicalSpace EG] [TopologicalSpace BG] [MulAction G EG] {ξ : EG → BG}
  {lam : AlgebraicTopology.singularCohomologyB ℤ BG ℤ 4}

namespace ComplementaryLemmas.ChernSimonsLine

/-- An element `σ` of the Chern–Simons line of a connection on a closed surface, a function of the
classifying maps `F` and the fundamental cycles `y`, agrees with the invariant section `v` of the
line `L_η`: at every section `q` of the bundle the value of `v`, read at the constant map one, is
`exp (2πi (∫_c α - h(π_*c))) σ(F, y)`. Here `α` is the Chern–Simons form of the universal
connection, `h` the cochain on its base and `c` a chain of the universal bundle with
`∂c = (F ∘ q)_*y`.

See more: freed-classical-chern-simons p.28
Convention: the source has the line of a closed surface for simply connected groups alone, by invariant sections; the line functor of the library, for all groups, is built from classifying maps; for simply connected groups this is a one-to-one isometry of the two (proved). -/
def Agrees {D : UniversalData I G ξ lam} {S : SurfaceField I G} (σ : D.line S.surface.orientation
    S.connection) (v : InvariantLine S.toBordered D.form) : Prop :=
  ∀ (q : Section S.toBordered) (Γ : q.Extension)
    (F : PrincipalBundle.connectionMaps D.connection S.connection) y c, Γ.1 = 1 →
      Manifold.chainBoundary 2 c = Manifold.pushChain (F.2.1.comp q.contMDiff_toFun) 2 y.chain →
        D.cochainPhase (Manifold.pushChain D.isSmooth.contMDiff_proj 3 c) * v.value q Γ =
          phase (Manifold.chainIntegral D.IP (D.bundle.chernSimonsForm I D.IP (k := 1) D.form
            ⟨D.connection, D.isConnection⟩) c) * σ.1 F y

end ComplementaryLemmas.ChernSimonsLine

namespace ChernSimons

open ComplementaryLemmas.ChernSimonsLine

-- Disable generation of `sizeOf_spec` and `injEq`, which are not needed and large.
set_option genSizeOfSpec false in
set_option genInjectivity false in
/-- An extension `(Y, P, A, s) ↦ L_{Y,A,s}` of the Chern–Simons lines to bordered fields: a
functor to Hermitian lines and isometries, with isometries for the empty surface, disjoint unions,
reversal of the orientation and gluing along circles, natural and compatible with each other. On
closed surfaces it is identified isometrically with the line functor, its products for disjoint
unions and its reversal. For simply connected `G` the lines are the lines `L_{η, r}` of invariant
sections, compatibly with these isometries and with the identification on closed surfaces, a
change of the trivialisation `r` has an isometry `K_{r'⁻¹r} ⊗ L_{η, r} → L_{η, r'}`, and the lines
depend smoothly on `η` and `r`. The lines of invariant sections themselves are an extension
(`FurtherNotions.exists_line_eq_invariantLine`), and the only one up to isometries
(`FurtherNotions.existsUnique_isometry_lineExtension`).

See more: freed-quinn-finite-gauge-group p.15
See more: freed-classical-chern-simons p.28
Convention: for simply connected `G`, the source's case, each line is its `L_{η, r}`, the invariant sections with cocycle `c_Y`, by an isometry respecting all maps, so both are unique (proved); other bundles may lack sections, there only the laws are asked; an extension is data, its existence a theorem; an isometry from a tensor product of lines is a bilinear map multiplicative on norms, one to a conjugate line a conjugate-linear isometry; a map of bordered fields enters through its bundle map, which determines it. -/
structure LineExtension (D : UniversalData I G ξ lam) where
  /-- The lines. -/
  Line : BorderedField I G → Type
  [normedAddCommGroup : ∀ W, NormedAddCommGroup (Line W)]
  [innerProductSpace : ∀ W, InnerProductSpace ℂ (Line W)]
  /-- The isometry of an isomorphism of fields. -/
  map : ∀ {W' W : BorderedField I G}, W'.Iso W → (Line W' ≃ₗᵢ[ℂ] Line W)
  /-- The identity goes to the identity. -/
  map_id : ∀ {W : BorderedField I G} (h : W.Iso W), h.map = id → ∀ x, map h x = x
  /-- A composite goes to the composite. -/
  map_comp : ∀ {W'' W' W : BorderedField I G} (g : W'.Iso W) (h : W''.Iso W') (k : W''.Iso W),
    k.map = g.map ∘ h.map → ∀ x, map k x = map g (map h x)
  /-- They are lines. -/
  finrank_eq_one : ∀ W, Module.finrank ℂ (Line W) = 1
  /-- On closed surfaces the line is the Chern–Simons line. -/
  closed : ∀ S : SurfaceField I G, Line S.toBordered ≃ₗ[ℂ] D.line S.surface.orientation S.connection
  /-- This identification is an isometry, the norm of a section of a Chern–Simons line being the
  modulus of any of its values. -/
  norm_closed : ∀ (S : SurfaceField I G) x F y, ‖(closed S x).1 F y‖ = ‖x‖
  /-- On closed surfaces the isometries are the maps of Chern–Simons lines. -/
  closed_map : ∀ {S' S : SurfaceField I G} (h : S'.Iso S) Ψ, IsPushforwardOf D h Ψ →
    ∀ x, closed S (map h.toBordered x) = Ψ (closed S' x)
  /-- The line of the empty surface is `ℂ`. -/
  unit : ∀ (W : BorderedField I G) [IsEmpty W.carrier], Line W ≃ₗᵢ[ℂ] ℂ
  /-- This is natural. -/
  unit_map : ∀ {W' W : BorderedField I G} [IsEmpty W'.carrier] [IsEmpty W.carrier]
    (h : W'.Iso W) x, unit W (map h x) = unit W' x
  /-- The product of the lines of the parts of a disjoint union. -/
  product : ∀ {W₁ W₂ W : BorderedField I G}, DisjointUnion W₁ W₂ W →
    (Line W₁ →ₗ[ℂ] Line W₂ →ₗ[ℂ] Line W)
  /-- It is an isometry from the tensor product. -/
  norm_product : ∀ {W₁ W₂ W : BorderedField I G} (u : DisjointUnion W₁ W₂ W) a b,
    ‖product u a b‖ = ‖a‖ * ‖b‖
  /-- It is natural in both fields. -/
  product_map : ∀ {W₁ W₂ W W₁' W₂' W' : BorderedField I G} (u : DisjointUnion W₁ W₂ W)
    (u' : DisjointUnion W₁' W₂' W') (g : W'.Iso W) (g₁ : W₁'.Iso W₁) (g₂ : W₂'.Iso W₂),
    g.map ∘ u'.mapLeft = u.mapLeft ∘ g₁.map → g.map ∘ u'.mapRight = u.mapRight ∘ g₂.map →
      ∀ a b, product u (map g₁ a) (map g₂ b) = map g (product u' a b)
  /-- It is associative. -/
  product_assoc : ∀ {W₁ W₂ W₃ W₁₂ W₂₃ W : BorderedField I G} (u : DisjointUnion W₁ W₂ W₁₂)
    (v : DisjointUnion W₁₂ W₃ W) (u' : DisjointUnion W₂ W₃ W₂₃) (v' : DisjointUnion W₁ W₂₃ W),
    v'.mapLeft = v.mapLeft ∘ u.mapLeft → v'.mapRight ∘ u'.mapLeft = v.mapLeft ∘ u.mapRight →
      v'.mapRight ∘ u'.mapRight = v.mapRight →
      ∀ a b c, product v (product u a b) c = product v' a (product u' b c)
  /-- It is symmetric. -/
  product_comm : ∀ {W₁ W₂ W : BorderedField I G} (u : DisjointUnion W₁ W₂ W)
    (u' : DisjointUnion W₂ W₁ W), u'.mapLeft = u.mapRight → u'.mapRight = u.mapLeft →
      ∀ a b, product u a b = product u' b a
  /-- The empty surface is its unit. -/
  product_unit : ∀ {W₁ W₂ W : BorderedField I G} [IsEmpty W₂.carrier] (u : DisjointUnion W₁ W₂ W)
    (g : W₁.Iso W), g.map = u.mapLeft → ∀ a b, product u a b = unit W₂ b • map g a
  /-- On closed surfaces it is the product of the Chern–Simons lines. -/
  closed_product : ∀ {S₁ S₂ S : SurfaceField I G} (h₁ : S₁.Hom S) (h₂ : S₂.Hom S)
    (u : DisjointUnion S₁.toBordered S₂.toBordered S.toBordered), u.mapLeft = h₁.map →
      u.mapRight = h₂.map → IsUnionProduct D h₁ h₂ (((product u).compl₁₂
        (closed S₁).symm.toLinearMap (closed S₂).symm.toLinearMap).compr₂ (closed S).toLinearMap)
  /-- The conjugate-linear isometry of reversal. -/
  reversal : ∀ W : BorderedField I G, Line W.reverse ≃ₛₗᵢ[starRingEnd ℂ] Line W
  /-- It is natural. -/
  reversal_map : ∀ {W' W : BorderedField I G} (h : W'.Iso W) x,
    reversal W (map h.reverse x) = map h (reversal W' x)
  /-- It is compatible with the empty surface. -/
  reversal_unit : ∀ (W : BorderedField I G) [IsEmpty W.carrier] [IsEmpty W.reverse.carrier] x,
    unit W (reversal W x) = starRingEnd ℂ (unit W.reverse x)
  /-- It is compatible with disjoint unions. -/
  reversal_product : ∀ {W₁ W₂ W : BorderedField I G} (u : DisjointUnion W₁ W₂ W)
    (u' : DisjointUnion W₁.reverse W₂.reverse W.reverse), u'.mapLeft = u.mapLeft →
      u'.mapRight = u.mapRight →
        ∀ a b, reversal W (product u' a b) = product u (reversal W₁ a) (reversal W₂ b)
  /-- On closed surfaces it is the reversal of the Chern–Simons lines. -/
  closed_reversal : ∀ S : SurfaceField I G,
    ∃ h : S.reverse.toBordered.Iso S.toBordered.reverse, ∃ Φ, h.map = id ∧ IsReversal D S Φ ∧
      ∀ x, closed S (reversal S.toBordered (map h x)) = Φ (closed S.reverse x)
  /-- The isometry of gluing. -/
  gluing : ∀ {W : BorderedField I G} (C : W.Cut), Line W ≃ₗᵢ[ℂ] Line C.cut
  /-- It is natural in maps that carry the circles and their section to each other. -/
  gluing_map : ∀ {W' W : BorderedField I G} (g : W'.Iso W) (C' : W'.Cut) (C : W.Cut)
    (gc : C'.cut.Iso C.cut) (k : C'.curve.carrier ≃ₘ⟮𝓡 1, 𝓡 1⟯ C.curve.carrier),
    C'.curve.orientation.Preserves C.curve.orientation k →
      C.curveSection ∘ k = g.map ∘ C'.curveSection → C.glueMap ∘ gc.map = g.map ∘ C'.glueMap →
      ∀ x, gluing C (map g x) = map gc (gluing C' x)
  /-- It is compatible with the empty surface. -/
  gluing_unit : ∀ {W : BorderedField I G} [IsEmpty W.carrier] (C : W.Cut) [IsEmpty C.cut.carrier]
    x, unit C.cut (gluing C x) = unit W x
  /-- It is compatible with disjoint unions. -/
  gluing_product : ∀ {W₁ W₂ W : BorderedField I G} (u : DisjointUnion W₁ W₂ W) (C₁ : W₁.Cut)
    (C₂ : W₂.Cut) (C : W.Cut) (v : DisjointUnion C₁.cut C₂.cut C.cut),
    C.glueMap ∘ v.mapLeft = u.mapLeft ∘ C₁.glueMap →
      C.glueMap ∘ v.mapRight = u.mapRight ∘ C₂.glueMap →
      ∀ a b, gluing C (product u a b) = product v (gluing C₁ a) (gluing C₂ b)
  /-- It is compatible with reversal. -/
  gluing_reversal : ∀ {W : BorderedField I G} (C : W.Cut) x,
    gluing C (reversal W x) = reversal C.cut (gluing C.reverse x)
  /-- For simply connected `G` the line is the line `L_{η, r}` of invariant sections. -/
  invariant : ∀ [SimplyConnectedSpace G] (W : BorderedField I G),
    Line W ≃ₗᵢ[ℂ] InvariantLine W D.form
  /-- The values of a vector at the sections `q` and `q · g` of the bundle differ by the cocycle
  `c_Y(q^*η, g)`; this follows from the field above. -/
  invariant_cocycle : ∀ [SimplyConnectedSpace G] (W : BorderedField I G) x (q q' : Section W)
    (g : W.carrier → G) (hg : ContMDiff W.IY I ∞ g), (∀ y, q' y = op (g y) • q y) → ∀ κ,
      IsCocycle D.form (fun y => ContinuousAlternatingMap.ofSubsingleton ℝ _ E 0
        (W.connection (q y) ∘L mfderiv W.IY W.IQ q y)) hg κ →
          IsProduct D.form ((invariant W x).eval q) κ ((invariant W x).eval q') :=
    fun W x => (invariant W x).2
  /-- An isomorphism of fields keeps the values at corresponding sections and extensions. -/
  invariant_map : ∀ [SimplyConnectedSpace G] {W' W : BorderedField I G} (h : W'.Iso W) (x : Line W')
    (q' : Section W') (q : Section W) (Γ' : q'.Extension) (Γ : q.Extension),
    q ∘ h.base = h.map ∘ q' → Γ.1 ∘ h.base = Γ'.1 →
      (invariant W (map h x)).value q Γ = (invariant W' x).value q' Γ'
  /-- The values of a product are the products of the values. -/
  invariant_product : ∀ [SimplyConnectedSpace G] {W₁ W₂ W : BorderedField I G}
    (u : DisjointUnion W₁ W₂ W) (a : Line W₁) (b : Line W₂) (q₁ : Section W₁) (q₂ : Section W₂)
    (q : Section W) (Γ₁ : q₁.Extension) (Γ₂ : q₂.Extension) (Γ : q.Extension),
    (∀ y, q (u.left y) = u.mapLeft (q₁ y)) → (∀ y, q (u.right y) = u.mapRight (q₂ y)) →
      (∀ y, Γ.1 (u.left y) = Γ₁.1 y) → (∀ y, Γ.1 (u.right y) = Γ₂.1 y) →
      (invariant W (product u a b)).value q Γ =
        (invariant W₁ a).value q₁ Γ₁ * (invariant W₂ b).value q₂ Γ₂
  /-- Reversal conjugates the values. -/
  invariant_reversal : ∀ [SimplyConnectedSpace G] (W : BorderedField I G) (x : Line W.reverse)
    (q' : Section W.reverse) (q : Section W) (Γ' : q'.Extension) (Γ : q.Extension),
    q.toFun = q'.toFun → Γ.1 = Γ'.1 →
      (invariant W (reversal W x)).value q Γ = starRingEnd ℂ ((invariant W.reverse x).value q' Γ')
  /-- Gluing keeps the values. -/
  invariant_gluing : ∀ [SimplyConnectedSpace G] {W : BorderedField I G} (C : W.Cut) (x : Line W)
    (q' : Section C.cut) (q : Section W) (Γ' : q'.Extension) (Γ : q.Extension),
    q ∘ C.glue = C.glueMap ∘ q' → Γ.1 ∘ C.glue = Γ'.1 →
      (invariant C.cut (gluing C x)).value q' Γ' = (invariant W x).value q Γ
  /-- On closed surfaces it is the element of the Chern–Simons line. -/
  invariant_closed : ∀ [SimplyConnectedSpace G] (S : SurfaceField I G) x,
    Agrees (closed S x) (invariant S.toBordered x)
  /-- The product `K_{r'⁻¹r} ⊗ L_{η, r} → L_{η, r'}` of a change of trivialisation. -/
  change : ∀ [SimplyConnectedSpace G] (W : BorderedField I G)
    (η : W.bundle.connections I W.IQ W.isSmooth) (r r' : BoundarySection W)
    (δ : W.circles.carrier → G), (∀ x, r.1 x = op (δ x) • r'.1 x) →
      (line D.form W.orientation W.incl δ →ₗ[ℂ] Line (withData W η r) →ₗ[ℂ] Line (withData W η r'))
  /-- It is an isometry from the tensor product. -/
  norm_change : ∀ [SimplyConnectedSpace G] W η r r' δ h κ x,
    ‖change W η r r' δ h κ x‖ = ‖κ‖ * ‖x‖
  /-- At a section `q` it is the product `K_{r'⁻¹r} ⊗ K_{r⁻¹∂q} → K_{r'⁻¹∂q}`. -/
  invariant_change : ∀ [SimplyConnectedSpace G] W η r r' δ h κ x
    (q : Section (withData W η r)) (q' : Section (withData W η r')), q.toFun = q'.toFun →
      IsProduct D.form κ ((invariant _ x).eval q) ((invariant _ (change W η r r' δ h κ x)).eval q')
  /-- The products of three trivialisations compose. -/
  change_change : ∀ [SimplyConnectedSpace G] W η r r' r'' δ δ' δ'' h h' h'' κ κ' κ'' x,
    IsProduct D.form κ' κ κ'' →
      change W η r' r'' δ' h' κ' (change W η r r' δ h κ x) = change W η r r'' δ'' h'' κ'' x
  /-- The lines depend smoothly on the connection and the trivialisation: along smooth families of
  them there are unit vectors that depend smoothly on the parameters. -/
  smooth : ∀ [SimplyConnectedSpace G] (W : BorderedField I G) {V : Type} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] (η : V → W.bundle.connections I W.IQ W.isSmooth)
    (r : V → BoundarySection W),
    (ContMDiff (𝓘(ℝ, V).prod W.IQ.tangent) 𝓘(ℝ, E) ∞
        (fun z : V × TangentBundle W.IQ W.bundle.E => @id E ((η z.1).1 z.2.1 z.2.2)) ∧
      ContMDiff (𝓘(ℝ, V).prod (𝓡 1)) W.IQ ∞ fun z : V × W.circles.carrier => (r z.1).1 z.2) →
      ∃ x : ∀ v, Line (withData W (η v) (r v)), (∀ v, ‖x v‖ = 1) ∧
        InvariantLine.IsSmoothFamily fun v => invariant _ (x v)

namespace LineExtension

variable {D : UniversalData I G ξ lam} (L : LineExtension D)

instance (W : BorderedField I G) : NormedAddCommGroup (L.Line W) := L.normedAddCommGroup W

instance (W : BorderedField I G) : InnerProductSpace ℂ (L.Line W) := L.innerProductSpace W

end LineExtension

end ChernSimons
