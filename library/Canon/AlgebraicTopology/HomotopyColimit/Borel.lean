import Canon.AlgebraicTopology.HomotopyColimit.BarFormula
import Mathlib.CategoryTheory.Action.Limits
import Mathlib.CategoryTheory.Action.Monoidal
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Topology.CWComplex.Abstract.Basic
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.Homotopy.Contractible

universe w v u

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra TopCat

namespace Action

section Copower

variable {M : Type u} [Category.{v} M] {G : Type w} [Monoid G]

/-- The copower `S ⊗ X = ∐_{s ∈ S} X` of an object by a `G`-set, with `g` sending the copy
indexed by `s` to the copy indexed by `g • s`. Dugger's `F(X)` is the case `S := G` (`free`);
`copowerMap (G ⧸ H)` gives the cells `G/H × ∂Dⁿ ⟶ G/H × Dⁿ` of `CellComplex`.
See more: Dugger, A primer on homotopy colimits, §14.12, unnumbered.
Catalogue: ht-con-free-bg-diagram-generated-by-an-object. -/
noncomputable def copower (S : Type w) [MulAction G S] (X : M) [HasCoproduct fun _ : S => X] :
    Action M G where
  V := ∐ fun _ : S => X
  ρ :=
    { toFun g := Sigma.desc fun s => Sigma.ι (fun _ : S => X) (g • s)
      map_one' := Sigma.hom_ext _ _ fun s => by simp [End.one_def]
      map_mul' g h := Sigma.hom_ext _ _ fun s => by simp [End.mul_def, mul_smul] }

/-- The map `S ⊗ X ⟶ S ⊗ Y` induced by `f : X ⟶ Y`, copy by copy.
See more: Dugger, A primer on homotopy colimits, §14.12, unnumbered.
Catalogue: ht-con-free-bg-diagram-generated-by-an-object. -/
noncomputable def copowerMap (S : Type w) [MulAction G S] {X Y : M} (f : X ⟶ Y)
    [HasCoproduct fun _ : S => X] [HasCoproduct fun _ : S => Y] :
    copower (G := G) S X ⟶ copower S Y where
  hom := Limits.Sigma.map fun _ => f
  comm g := Sigma.hom_ext _ _ fun s => by
    change Sigma.ι _ s ≫ Limits.Sigma.desc (fun t => Sigma.ι (fun _ : S => X) (g • t)) ≫
      Limits.Sigma.map (fun _ => f) = Sigma.ι _ s ≫ Limits.Sigma.map (fun _ => f) ≫
      Limits.Sigma.desc (fun t => Sigma.ι (fun _ : S => Y) (g • t))
    simp

/-- The free `BG`-diagram `F(X) = G ⊗ X` on an object `X` of `M`: one copy of `X` for each
element of `G`, where `g` sends copy `h` to copy `g * h`, a permutation when `G` is a group.
See more: Dugger, A primer on homotopy colimits, §14.12, unnumbered.
Catalogue: ht-con-free-bg-diagram-generated-by-an-object. -/
noncomputable abbrev free (G : Type w) [Monoid G] (X : M) [HasCoproduct fun _ : G => X] :
    Action M G :=
  copower G X

end Copower

variable {G : Type u} [Group G]

/-- A `G`-cell complex: a `G`-space `X` with `⊥ ⟶ X` a transfinite composition, indexed by a
well-ordered `J`, of attachments of cells `G/H × ∂Dⁿ ⟶ G/H × Dⁿ`, `H` any subgroup of `G`.
See more: Dugger, A primer on homotopy colimits, p. 63, prose.
Catalogue: ht-def-g-cw-complex. -/
structure CellComplex (X : Action TopCat.{u} G) where
  /-- The well-ordered set of attaching steps. -/
  J : Type u
  [linearOrder : LinearOrder J] [orderBot : OrderBot J]
  [succOrder : SuccOrder J] [wellFoundedLT : WellFoundedLT J]
  /-- The cell structure: cells `G/H × ∂Dⁿ ⟶ G/H × Dⁿ` indexed by `(H, n)`. -/
  cells : RelativeCellComplex.{u} (fun (_ : J) (p : Subgroup G × ℕ) =>
    copowerMap (G ⧸ p.1) (diskBoundaryInclusion.{u} p.2)) (initial.to X)

/-- The orbit space `X/G` of a space `X` with an action of a group `G` by continuous maps: the set
of orbits with the quotient topology, and, as a functor, the map of orbit spaces induced by an
equivariant map. It is homeomorphic to Mathlib's `MulAction.orbitRel.Quotient G (ToType X)`
(`Action.Sanity.orbitSpaceHomeomorph`).
See more: standard textbooks
Convention: `G` is an abstract group acting by continuous maps, as a topology on `G` plays no part in the quotient; orbit spaces of equivariant maps are included, making a functor.
See more: Dugger, A primer on homotopy colimits, §3.10, p. 15, unnumbered (prose).
Catalogue: ht-def-orbit-space. -/
noncomputable def orbitSpace : Action TopCat.{u} G ⥤ TopCat.{u} where
  obj X := TopCat.of (Quot fun x y : X.V => ∃ g : G, TopCat.Hom.hom (X.ρ g) x = y)
  map {X Y} f := TopCat.ofHom ⟨Quot.map f.hom.hom fun x y ⟨g, h⟩ => ⟨g, by
      rw [← h]; exact (ConcreteCategory.congr_hom (f.comm g) x).symm⟩,
    continuous_quot_lift _ (continuous_quot_mk.comp f.hom.hom.continuous)⟩
  map_id _ := TopCat.ext (Quot.ind fun _ => rfl)
  map_comp _ _ := TopCat.ext (Quot.ind fun _ => rfl)

/-- Auxiliary: the balanced product `E ×_G X = (E × X)/G`, `G` acting diagonally, for an
arbitrary `G`-space `E`: `E` need be neither free nor contractible. The Borel construction
`EG ×_G X` is the case of a contractible free `G`-cell complex `E`
(`TopGSpace.IsUniversalFree`).
For a right action written `e g := g⁻¹ e`, the relation `(e, x) ∼ (e g, g⁻¹ x)` of Davis–Kirk's
`P ×_G F` is this diagonal relation (`Action.Sanity.balancedProduct_rightForm_homeomorph`).
Lurie (Elliptic cohomology III, §1.1, p. 5) and Schommer-Pries (§13, p. 28) print the factors in
the other order, `(X × EG)/G`; the braiding of `Action TopCat G` induces a homeomorphism
`balancedProduct E X ≃ₜ balancedProduct X E` sending `[(e, x)]` to `[(x, e)]`
(`Action.Sanity.balancedProduct_swap`).
Regime: Riehl's `Top` is a convenient category of spaces, whose product is the k-ification of the
product topology; here the product is that of `TopCat`, the plain product topology: the k-ified
product is not carried.
See more: Dugger, A primer on homotopy colimits, §3.10, p. 15, unnumbered (prose) (auxiliary).
See more: Lurie, Elliptic cohomology III, §1.1, unnumbered (p. 5, prose) (auxiliary).
Original citation: Riehl, Categorical Homotopy Theory, Example 6.4.11.
See more: Malkiewich, Spectra and stable homotopy theory, §5.8, Exercise 14 (auxiliary); Guillou,
Equivariant homotopy and cohomology, Definition 2.1.40.
Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, Definition 4.6.
See more: Miller, Lectures on Algebraic Topology, Lecture 31 (balanced product); Malkiewich, Spectra
and stable homotopy theory; Guillou, Equivariant homotopy and cohomology, Definition 2.1.40 (there
named 'the Borel construction' `P ×_G F`, `P` a principal `G`-bundle acted on the right; here `E` is
any `G`-space acted on the left).
Catalogue: ht-def-borel-construction-homotopy-quotient. -/
noncomputable def balancedProduct (E X : Action TopCat.{u} G) : TopCat.{u} :=
  orbitSpace.obj (E ⊗ X)

/-- The space `Top^G(E, X)` of `G`-equivariant maps, a subspace of `C(E, X)` (compact-open).
Original citation: Riehl, Categorical Homotopy Theory, Example 6.5.8.
See more: Guillou, Equivariant homotopy and cohomology, §2.1, (2.1.22).
See more: Schwede, Symmetric spectra, p. 431, unnumbered (prose, preceding (4.3)).
Catalogue: ht-def-homotopy-fixed-points-3. -/
def equivariantMaps (E X : Action TopCat.{u} G) : TopCat.{u} :=
  TopCat.of {f : C(E.V, X.V) //
    ∀ g : G, f.comp (TopCat.Hom.hom (E.ρ g)) = (TopCat.Hom.hom (X.ρ g)).comp f}

/-- The fixed-point space `X^G = {x | g x = x for all g}`, the limit of `X : BG ⥤ Top`. It is
Mathlib's `MulAction.fixedPoints G (ToType X)` (`Action.Sanity.fixedPointsHomeomorph`).
Original citation: Riehl, Categorical Homotopy Theory, Example 6.5.8.
See more: Guillou, Equivariant homotopy and cohomology (class notes, Math 751, Fall 2020), Definition
2.1.15 and (2.1.22); Lyubich, Conformal Geometry and Dynamics of Quadratic Polynomials, vol I-II,
1.5.1.
See more: Schwede, Symmetric spectra, p. 431, unnumbered (prose, preceding (4.3)).
Catalogue: ht-def-homotopy-fixed-points-3. -/
def fixedPoints (X : Action TopCat.{u} G) : TopCat.{u} :=
  TopCat.of {x : X.V // ∀ g : G, TopCat.Hom.hom (X.ρ g) x = x}

section Topological

variable (G) [TopologicalSpace G] [IsTopologicalGroup G]

/-- The homogeneous bar construction `B(G, G, X)`: `[n] ↦ Gⁿ⁺¹ × X` (product topology), `G`
acting diagonally, faces deleting and degeneracies repeating a coordinate of `Gⁿ⁺¹`.
Original citation: Riehl, Categorical Homotopy Theory, Example 9.2.10.
See more: Cohen, Bundles, Manifolds, and Homotopy; Cohen, Bundles, Homotopy, and Manifolds.
Catalogue: ht-con-homotopy-orbits-and-homotopy-fixed-points. -/
def homogeneousBar (X : Action TopCat.{u} G) : SimplicialObject (Action TopCat.{u} G) where
  obj n :=
    { V := TopCat.of ((Fin (n.unop.len + 1) → G) × X.V)
      ρ :=
        { toFun g := TopCat.ofHom ⟨fun p => (fun i => g * p.1 i, TopCat.Hom.hom (X.ρ g) p.2),
            (continuous_pi fun i => (continuous_const_mul g).comp ((continuous_apply i).comp
              continuous_fst)).prodMk ((TopCat.Hom.hom (X.ρ g)).continuous.comp continuous_snd)⟩
          map_one' := TopCat.ext fun p =>
            Prod.ext (funext fun i => one_mul (p.1 i))
              (show TopCat.Hom.hom (X.ρ 1) p.2 = p.2 by rw [Action.ρ_one]; rfl)
          map_mul' g h := TopCat.ext fun p =>
            Prod.ext (funext fun i => mul_assoc g h (p.1 i))
              (show TopCat.Hom.hom (X.ρ (g * h)) p.2 =
                  TopCat.Hom.hom (X.ρ g) (TopCat.Hom.hom (X.ρ h) p.2) by
                rw [map_mul]; rfl) } }
  map f :=
    { hom := TopCat.ofHom ⟨fun p => (p.1 ∘ f.unop.toOrderHom, p.2),
        (continuous_pi fun i => (continuous_apply _).comp continuous_fst).prodMk continuous_snd⟩
      comm _ := rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

variable {G} in
/-- Auxiliary: the realization `|S|` of a simplicial `G`-space, with `g` acting by `|g|`. -/
noncomputable def simplicialRealization (S : SimplicialObject (Action TopCat.{u} G)) :
    Action TopCat.{u} G where
  V := SimplicialObject.geometricRealization.obj (S ⋙ Action.forget _ _)
  ρ :=
    { toFun g := SimplicialObject.geometricRealization.map
        { app n := (S.obj n).ρ g, naturality _ _ f := ((S.map f).comm g).symm }
      map_one' := by
        refine Eq.trans (congrArg SimplicialObject.geometricRealization.map ?_)
          (SimplicialObject.geometricRealization.map_id _)
        exact NatTrans.ext (funext fun n => (S.obj n).ρ.map_one)
      map_mul' g h := by
        refine Eq.trans (congrArg SimplicialObject.geometricRealization.map ?_)
          (SimplicialObject.geometricRealization.map_comp _ _)
        exact NatTrans.ext (funext fun n => (S.obj n).ρ.map_mul g h) }

variable {G} in
/-- The `G`-space `|B(G, G, X)|`: the geometric realization of the two-sided bar construction of
a space `X` with an action of the topological group `G`, with levels `Gⁿ⁺¹ × X` and `g` acting
diagonally. Its orbit space is the homotopy orbit space `X_{hG} = B(*, G, X)`
(`Action.Sanity.Topological.exists_homotopyOrbits_iso_orbitSpace_realization`); for a point `X`
it is `barEG G`.
Original citation: Riehl (2014), Categorical homotopy theory, p.131.
See more: Blumberg–Mandell, Localization for THH(ku), arXiv:1111.4003, Definition 1.4.3; May, What
precisely are E∞ ring spaces and E∞ ring spectra?, arXiv:0903.2813; Mandell, Operads and operadic
algebras in homotopy theory, arXiv:1912.13047
Convention: topological spaces with the product topology; in Riehl's convenient category the products are the same for locally compact `G` and compactly generated `X`. The action of `G` on `X` need only be by continuous maps, and `X` need not be a cell complex.
Original citation: Riehl, Categorical Homotopy Theory, Example 9.2.10.
See more: Cohen, Bundles, Manifolds, and Homotopy; Cohen, Bundles, Homotopy, and Manifolds.
Catalogue: ht-con-homotopy-orbits-and-homotopy-fixed-points. -/
noncomputable def realization (X : Action TopCat.{u} G) : Action TopCat.{u} G :=
  simplicialRealization (homogeneousBar G X)

/-- The homotopy orbit space `X_{hG} = B(*, G, X) = |[n] ↦ (Gⁿ⁺¹ × X)/G|`.
The print's regime is not carried here: a continuous action `G × X → X` and a cell complex `X`.
Original citation: Riehl, Categorical Homotopy Theory, Example 9.2.10.
See more: Cohen, Bundles, Manifolds, and Homotopy; Cohen, Bundles, Homotopy, and Manifolds.
Catalogue: ht-con-homotopy-orbits-and-homotopy-fixed-points. -/
noncomputable def homotopyOrbits (X : Action TopCat.{u} G) : TopCat.{u} :=
  SimplicialObject.geometricRealization.obj (homogeneousBar G X ⋙ orbitSpace)

/-- The free contractible `G`-space `|B(G, G, *)| = |[n] ↦ Gⁿ⁺¹|` of a topological group.
Riehl's print writes the weight as `B(*, G, G)`, a space with a right `G`-action, not
`B(G, G, *)`: this is the homogeneous model, `G` acting on the left diagonally. The shear
`(g₀, …, gₙ) ↦ (g₁⁻¹ g₀, …, gₙ⁻¹ gₙ₋₁; g₀⁻¹)` identifies it, as a left `G`-space, with
`|B(*, G, G)|`, levels `* × Gⁿ × G` with the faces of Riehl's two-sided simplicial bar
construction (Definition 4.2.1), the right action on the last factor made left by `g ↦ g⁻¹`
(`Action.Sanity.Topological.barEGIsoInhomBar`; `inhomBar`'s maps are carried through the shear).
The slot `g₀⁻¹`, listed last, is the point of `F(d₀) = G` and abuts the first arrow `g₁⁻¹ g₀`,
not `gₙ⁻¹ gₙ₋₁`: the string composes as `gₙ⁻¹ gₙ₋₁ ⋯ g₁⁻¹ g₀ · g₀⁻¹ = gₙ⁻¹`. So deleting `g₀` is
Riehl's `d₀`, `F` applied to the first arrow (`g₁⁻¹ = g₁⁻¹ g₀ · g₀⁻¹`); deleting an inner `gᵢ`
composes the two arrows beside it; deleting `gₙ` is Riehl's last face, the last arrow dropped;
repeating `gᵢ` inserts an identity arrow. The `i`-th face and degeneracy of `B(G, G, *)` are
Riehl's `i`-th at every level: in `Action.Sanity.Topological`, `shear_end`, `shear_inner` on the
shear, and `inhomBar_face_zero_succ`, `inhomBar_face_inner`, `inhomBar_face_last_succ`,
`inhomBar_degeneracy` on `inhomBar`. Riehl reaches `Top^G(B(*, G, G), X)` through the enriched
analog of the isomorphism (7.7.5).
Original citation: Riehl (2014), Categorical homotopy theory, p.131.
See more: Blumberg–Mandell, Localization for THH(ku), arXiv:1111.4003, Definition 1.4.3; May, What
precisely are E∞ ring spaces and E∞ ring spectra?, arXiv:0903.2813; Mandell, Operads and operadic
algebras in homotopy theory, arXiv:1912.13047
Convention: topological spaces with the product topology; in Riehl's convenient category the products are the same for locally compact `G`. The homogeneous model of `B(*, G, G)`, isomorphic to it as a left `G`-space.
Original citation: Riehl, Categorical Homotopy Theory, Example 9.2.10.
See more: Cohen, Bundles, Manifolds, and Homotopy; Cohen, Bundles, Homotopy, and Manifolds.
Catalogue: ht-con-homotopy-orbits-and-homotopy-fixed-points. -/
noncomputable def barEG : Action TopCat.{u} G :=
  realization (𝟙_ (Action TopCat.{u} G))

/-- The homotopy fixed point space `X^{hG} = Top^G(|B(G, G, *)|, X)`.
Riehl's print reads `Top^G(B(*, G, G), X)`; through the shear this is `Top^G(|B(*, G, G)|, X)`
(`Action.Sanity.Topological.nonempty_barHomotopyFixedPoints_homeomorph_inhomBar`). The print's
regime is not carried here: a continuous action `G × X → X`, cell-complex values and Riehl's
convenient category of spaces; here `TopCat`, with product and compact-open topologies.
Original citation: Riehl (2014), Categorical homotopy theory, p.131.
See more: Blumberg–Mandell, Localization for THH(ku), arXiv:1111.4003, Definition 1.4.3; May, What
precisely are E∞ ring spaces and E∞ ring spectra?, arXiv:0903.2813; Mandell, Operads and operadic
algebras in homotopy theory, arXiv:1912.13047
Convention: topological spaces with the product and the compact-open topology, not Riehl's convenient category. The action of `G` on `X` need only be by continuous maps, and `X` need not be a cell complex.
Original citation: Riehl, Categorical Homotopy Theory, Example 9.2.10.
See more: Cohen, Bundles, Manifolds, and Homotopy; Cohen, Bundles, Homotopy, and Manifolds.
Catalogue: ht-con-homotopy-orbits-and-homotopy-fixed-points. -/
noncomputable def barHomotopyFixedPoints (X : Action TopCat.{u} G) : TopCat.{u} :=
  equivariantMaps (barEG G) X

end Topological

end Action
