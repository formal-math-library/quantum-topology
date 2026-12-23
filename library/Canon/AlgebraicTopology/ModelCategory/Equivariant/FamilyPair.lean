import Canon.AlgebraicTopology.ModelCategory.Equivariant.Family
import Canon.AlgebraicTopology.OrthogonalSpace.GlobalFamily
import Canon.AlgebraicTopology.Spectrum.Equivariant.Diagram.GSpace
import Mathlib.CategoryTheory.Monoidal.Category
import Mathlib.CategoryTheory.Shift.ShiftedHom

universe u

open CategoryTheory Limits HomotopicalAlgebra unitInterval MonoidalCategory

noncomputable section

namespace ClosedSubgroup

variable (G : Type u) [Group G] [TopologicalSpace G]

/-- The family `P_G` of proper closed subgroups of `G`: the closed `H` with `H ≠ G`, i.e. `F[G]`,
the closed subgroups not containing `G` (`familyNotContaining ⊤`).
See more: Schwede, Global homotopy theory, §3.3, unnumbered, p. 292, prose.
Catalogue: ht-def-universal-space-for-a-family-of-subgroups-2. -/
def properFamily : Set (ClosedSubgroup G) := familyNotContaining (⊤ : Subgroup G)

/-- `F ∩ G`: the closed subgroups of `G` which, as topological groups, belong to the global family
`F` (a class of compact Lie groups, given as a predicate on topological groups); this is
`GlobalFamily.restrict F G` with its members read as closed subgroups.
See more: Schwede, Global homotopy theory, §4.5, unnumbered, p. 440, prose.
Catalogue: ht-def-the-subfamily-f-g-and-its-universal-space-e-f-g. -/
def ofGlobalFamily (F : ∀ (K : Type u) [Group K] [TopologicalSpace K], Prop) :
    Set (ClosedSubgroup G) :=
  {H | H.toSubgroup ∈ GlobalFamily.restrict F G}

variable {G}

/-- `(𝒞', 𝒞)` is an adjacent pair: `𝒞` and `𝒞'` are each a family, a set of closed subgroups
closed under passing to subconjugates (here: every closed subgroup `K ≤ gHg⁻¹` of a
conjugate of a member `H` is a member), `𝒞 ⊆ 𝒞'`, and `𝒞' \ 𝒞` is exactly one conjugacy class
`{gHg⁻¹ | g ∈ G}` of closed subgroups (in particular it is non-empty).
Argument order: the source writes the pair `(F', F)`, the larger family first; `IsAdjacent 𝒞 𝒞'`
takes the smaller family `𝒞` first.
See more: Lewis–May–Steinberger, Equivariant stable homotopy theory, §7, unnumbered, prose
(opening paragraph of §7, p. 273).
Catalogue: ht-def-adjacent-pair-of-families. -/
def IsAdjacent (𝒞 𝒞' : Set (ClosedSubgroup G)) : Prop :=
  (∀ H ∈ 𝒞, ∀ K : ClosedSubgroup G, ∀ g : G,
      K.toSubgroup ≤ H.toSubgroup.map (MulAut.conj g).toMonoidHom → K ∈ 𝒞) ∧
  (∀ H ∈ 𝒞', ∀ K : ClosedSubgroup G, ∀ g : G,
      K.toSubgroup ≤ H.toSubgroup.map (MulAut.conj g).toMonoidHom → K ∈ 𝒞') ∧
  𝒞 ⊆ 𝒞' ∧ ∃ H ∈ 𝒞' \ 𝒞, ∀ K : ClosedSubgroup G,
    K ∈ 𝒞' \ 𝒞 ↔ ∃ g : G, K.toSubgroup = H.toSubgroup.map (MulAut.conj g).toMonoidHom

end ClosedSubgroup

namespace ContAction

variable {G : Type u} [Group G] [TopologicalSpace G]

/-- `E` is a universal space `EP_G` for the family `P_G` of proper closed subgroups: a universal
space for `P_G` (Definition B.10: `P_G`-cofibrant, `E^H` weakly contractible for `H ∈ P_G`) without
`G`-fixed points.
See more: Schwede, Global homotopy theory, §3.3, unnumbered, p. 292, prose.
Catalogue: ht-def-universal-space-for-a-family-of-subgroups-2. -/
def IsProperUniversalSpace [CategoryWithWeakEquivalences TopCat.{u}]
    [CategoryWithFibrations TopCat.{u}] (E : ContAction TopCat.{u} G) : Prop :=
  IsUniversalSpace TopCat.{u} G (ClosedSubgroup.properFamily G) E ∧
    ∀ x : E.obj.V, ∃ g : G, TopCat.Hom.hom (E.obj.ρ g) x ≠ x

/-- `X_𝓕`: the points `x` of the `G`-space `X` whose isotropy group `G_x = {g | g x = x}` does not
belong to `𝓕`. For `𝓕 = {e}` this is the singular set (the points with nontrivial isotropy); for
`𝓕 = F[N]` (the closed subgroups not containing `N`) it is the fixed-point set, `X_{F[N]} = X^N`.
See more: Lewis–May–Steinberger, Equivariant stable homotopy theory, §9, unnumbered, p. 104, prose.
Catalogue: ht-def-the-subspace-x-of-points-with-isotropy-in. -/
def isotropySubspace (X : ContAction TopCat.{u} G) (𝓕 : Set (ClosedSubgroup G)) : Set X.obj.V :=
  {x | ∀ H ∈ 𝓕, ¬ ∀ g : G, g ∈ H ↔ TopCat.Hom.hom (X.obj.ρ g) x = x}

/-- The `G`-map `X ⟶ ∗` to the one-point `G`-space `ContAction.point G` (for `X = EP_G`, the map
whose unreduced mapping cone is `ẼP_G`).
See more: Schwede, Global homotopy theory, §3.3, unnumbered, p. 292, prose.
Catalogue: ht-con-the-space-p-g-unreduced-suspension-of-ep-g. -/
def toPoint (X : ContAction TopCat.{u} G) : X ⟶ point G :=
  ⟨⟨TopCat.ofHom ⟨fun _ => PUnit.unit, continuous_const⟩, fun _ => TopCat.ext fun _ => rfl⟩⟩

/-- The gluing relation of the unreduced mapping cone of `f : X → Y` on `∗ ⊔ X × [0, 1] ⊔ Y`.
See more: Lewis–May–Steinberger, Equivariant stable homotopy theory, §7, unnumbered, prose
(opening paragraph of §7, p. 273).
Catalogue: ht-con-the-relative-universal-space-e-f-f-for-an-inclusion-of-famil. -/
inductive ConeRel {X Y : Type u} (f : X → Y) :
    PUnit.{u + 1} ⊕ X × I ⊕ Y → PUnit.{u + 1} ⊕ X × I ⊕ Y → Prop
  /-- `(x, 0) ∼ ∗`, the cone point. -/
  | zero (x : X) : ConeRel f (.inr (.inl (x, 0))) (.inl PUnit.unit)
  /-- `(x, 1) ∼ f x`. -/
  | one (x : X) (y : Y) (h : f x = y) : ConeRel f (.inr (.inl (x, 1))) (.inr (.inr y))

variable [LocallyCompactSpace G]

/-- The unreduced mapping cone `C f = (∗ ⊔ X × [0, 1] ⊔ Y)/((x, 0) ∼ ∗, (x, 1) ∼ f x)` of a `G`-map
`f : X ⟶ Y`, with the quotient topology, `G` acting on `X` and `Y` and trivially on `∗`, `[0, 1]`.
See more: Lewis–May–Steinberger, Equivariant stable homotopy theory, §7, unnumbered, prose
(opening paragraph of §7, p. 273).
Catalogue: ht-con-the-relative-universal-space-e-f-f-for-an-inclusion-of-famil. -/
def mappingCone {X Y : ContAction TopCat.{u} G} (f : X ⟶ Y) : ContAction TopCat.{u} G :=
  let act (g : G) : PUnit.{u + 1} ⊕ X.obj.V × I ⊕ Y.obj.V → PUnit.{u + 1} ⊕ X.obj.V × I ⊕ Y.obj.V :=
    Sum.map id (Sum.map (Prod.map (TopCat.Hom.hom (X.obj.ρ g)) id) (TopCat.Hom.hom (Y.obj.ρ g)))
  have pres (g : G) : ∀ s t, ConeRel f.hom.hom s t → ConeRel f.hom.hom (act g s) (act g t) := by
    rintro _ _ (x | ⟨x, y, rfl⟩)
    · exact .zero _
    · exact .one _ _ (ConcreteCategory.congr_hom (f.hom.comm g) x)
  have cont (g : G) : Continuous (act g) :=
    continuous_id.sumMap (((TopCat.Hom.hom (X.obj.ρ g)).continuous.prodMap continuous_id).sumMap
      (TopCat.Hom.hom (Y.obj.ρ g)).continuous)
  have hX : Continuous fun p : G × X.obj.V => TopCat.Hom.hom (X.obj.ρ p.1) p.2 :=
    (Action.isContinuous_def _).1 X.property
  have hY : Continuous fun p : G × Y.obj.V => TopCat.Hom.hom (Y.obj.ρ p.1) p.2 :=
    (Action.isContinuous_def _).1 Y.property
  have key : Continuous fun p : G × (PUnit.{u + 1} ⊕ X.obj.V × I ⊕ Y.obj.V) => act p.1 p.2 := by
    refine Continuous.congr (((continuous_inl.comp continuous_snd).sumElim (continuous_inr.comp
      (((continuous_inl.comp ((hX.comp (continuous_fst.prodMk (continuous_fst.comp
        continuous_snd))).prodMk (continuous_snd.comp continuous_snd))).sumElim
          (continuous_inr.comp hY)).comp (Homeomorph.prodSumDistrib).continuous))).comp
            (Homeomorph.prodSumDistrib).continuous) ?_
    rintro ⟨g, _ | ⟨x, t⟩ | y⟩ <;> rfl
  ⟨⟨TopCat.of (Quot (ConeRel f.hom.hom)),
    { toFun g := TopCat.ofHom ⟨Quot.lift (fun s => Quot.mk _ (act g s))
          fun s t h => Quot.sound (pres g s t h),
        continuous_quot_lift _ (continuous_quot_mk.comp (cont g))⟩
      map_one' := TopCat.ext fun q => Quot.inductionOn q fun s => congrArg (Quot.mk _) <| by
        rcases s with _ | ⟨x, t⟩ | y <;>
          simp only [act, Sum.map_inl, Sum.map_inr, id_eq, map_one, End.one_def, TopCat.hom_id,
            ContinuousMap.coe_id, Prod.map_id]
      map_mul' g g' := TopCat.ext fun q => Quot.inductionOn q fun s => congrArg (Quot.mk _) <| by
        rcases s with _ | ⟨x, t⟩ | y <;>
          simp only [act, Sum.map_inl, Sum.map_inr, id_eq, map_mul, End.mul_def, TopCat.hom_comp,
            ContinuousMap.coe_comp, Prod.map_apply, Function.comp_apply] }⟩,
    (Action.isContinuous_def _).2 <| isQuotientMap_quot_mk.continuous_lift_prod_right <|
      continuous_quot_mk.comp key⟩

/-- The cone point `∗` of `C f`, its basepoint.
See more: Lewis–May–Steinberger, Equivariant stable homotopy theory, §7, unnumbered, prose
(opening paragraph of §7, p. 273).
Catalogue: ht-con-the-relative-universal-space-e-f-f-for-an-inclusion-of-famil. -/
def mappingCone.conePoint {X Y : ContAction TopCat.{u} G} (f : X ⟶ Y) : (mappingCone f).obj.V :=
  Quot.mk _ (.inl PUnit.unit)

/-- The `G`-map `Y ⟶ C f`, `y ↦ [y]`, including the target of `f : X ⟶ Y` into its unreduced
mapping cone: `EF' → E(F', F)`, and for `f = toPoint E` the second pole `∗ → C f`, which with the
cone point gives `S⁰ → C f`.
See more: Lewis–May–Steinberger, Equivariant stable homotopy theory, §7, unnumbered, prose
(opening paragraph of §7, p. 273).
Catalogue: ht-con-the-relative-universal-space-e-f-f-for-an-inclusion-of-famil. -/
def mappingCone.inr {X Y : ContAction TopCat.{u} G} (f : X ⟶ Y) : Y ⟶ mappingCone f :=
  ⟨⟨TopCat.ofHom ⟨fun y => Quot.mk _ (.inr (.inr y)),
    continuous_quot_mk.comp (continuous_inr.comp continuous_inr)⟩, fun _ => rfl⟩⟩

variable [CategoryWithWeakEquivalences TopCat.{u}] [CategoryWithFibrations TopCat.{u}]

/-- `ẼP_G`: the unreduced suspension of `EP_G`, the based `G`-space `collapseCofiber G E`, i.e. the
cofibre of `(EP_G)₊ → S⁰` (`G`-homeomorphic to the unreduced mapping cone of
`toPoint E : EP_G ⟶ ∗`). It is based at `Based.pt`, the pole at the end `1` of `[0, 1]`; the other
pole is `properCofiber.pole`. Which pole is the basepoint is immaterial: `t ↦ 1 - t` is a
`G`-homeomorphism of the unreduced suspension exchanging them.
See more: Schwede, Global homotopy theory, §3.3, unnumbered, p. 292, prose.
Catalogue: ht-con-the-space-p-g-unreduced-suspension-of-ep-g. -/
def properCofiber (E : ContAction TopCat.{u} G) (_hE : IsProperUniversalSpace E) : Based G :=
  collapseCofiber G E

/-- The second pole of `ẼP_G`, the end `0` of `[0, 1]` (the class of `.inr false`): the image of the
non-basepoint of `S⁰` under `S⁰ → ẼP_G`, the basepoint going to `Based.pt`.
See more: Schwede, Global homotopy theory, §3.3, unnumbered, p. 292, prose.
Catalogue: ht-con-the-space-p-g-unreduced-suspension-of-ep-g. -/
def properCofiber.pole (E : ContAction TopCat.{u} G) (hE : IsProperUniversalSpace E) :
    (properCofiber E hE).right.obj.V :=
  Quot.mk _ (.inr false)

/-- `E(𝒞', 𝒞)`: for universal spaces `E = E𝒞`, `E' = E𝒞'` of families `𝒞 ⊆ 𝒞'` and a `G`-map
`f : E ⟶ E'` (unique up to `G`-homotopy), the unreduced mapping cone of `f` as a based `G`-space,
based at its cone point `mappingCone.conePoint f` (a `G`-fixed point). For `𝒞 = ∅`, `E = ∅` and
this is `E'₊`.
See more: Lewis–May–Steinberger, Equivariant stable homotopy theory, §7, unnumbered, prose
(opening paragraph of §7, p. 273).
Catalogue: ht-con-the-relative-universal-space-e-f-f-for-an-inclusion-of-famil. -/
def relativeUniversalSpace {𝒞 𝒞' : Set (ClosedSubgroup G)} (_h : 𝒞 ⊆ 𝒞')
    {E E' : ContAction TopCat.{u} G} (_hE : IsUniversalSpace TopCat.{u} G 𝒞 E)
    (_hE' : IsUniversalSpace TopCat.{u} G 𝒞' E') (f : E ⟶ E') : Based G :=
  Under.mk (Y := mappingCone f) (ObjectProperty.homMk
    ⟨TopCat.ofHom (ContinuousMap.const _ (mappingCone.conePoint f)), fun _ => rfl⟩)

end ContAction

namespace GSpectrum

variable {𝒮 : Type*} [Category 𝒮] [MonoidalCategory 𝒮] (c E : 𝒮)

/-- `E[𝒞', 𝒞]ₙ^G`, the homology theory represented by `E(𝒞', 𝒞) ∧ E`: `X ↦ πₙ((c ∧ E) ∧ X)`, `c` the
suspension spectrum of `E(𝒞', 𝒞)`, `π n` the `n`-th homotopy group functor.
See more: Lewis–May–Steinberger, Equivariant stable homotopy theory, Definitions 8.1 (p. 277).
Catalogue: ht-def-homology-and-cohomology-theories-concentrated-between-two-fa. -/
def concentratedHomology {A : Type*} [Category A] (π : ℤ → 𝒮 ⥤ A) (n : ℤ) : 𝒮 ⥤ A :=
  tensorLeft (c ⊗ E) ⋙ π n

/-- `Eₙ^G[𝒞', 𝒞]`: `X ↦ Eₙ^G(E(𝒞', 𝒞) ∧ X) = πₙ(E ∧ (c ∧ X))`.
See more: Lewis–May–Steinberger, Equivariant stable homotopy theory, Definitions 8.1 (p. 277).
Catalogue: ht-def-homology-and-cohomology-theories-concentrated-between-two-fa. -/
def homologyConcentrated {A : Type*} [Category A] (π : ℤ → 𝒮 ⥤ A) (n : ℤ) : 𝒮 ⥤ A :=
  tensorLeft c ⋙ tensorLeft E ⋙ π n

variable [HasShift 𝒮 ℤ] (X : 𝒮) (n : ℤ)

/-- `E[𝒞', 𝒞]^n_G(X) = [X, Σⁿ(c ∧ E)]`, the cohomology theory represented by `E(𝒞', 𝒞) ∧ E`.
See more: Lewis–May–Steinberger, Equivariant stable homotopy theory, Definitions 8.1 (p. 277).
Catalogue: ht-def-homology-and-cohomology-theories-concentrated-between-two-fa. -/
def concentratedCohomology : Type _ := ShiftedHom X (c ⊗ E) n

/-- `E^n_G[𝒞', 𝒞](X) = E^n_G(E(𝒞', 𝒞) ∧ X) = [c ∧ X, Σⁿ E]`, represented by `F(E(𝒞', 𝒞), E)`.
See more: Lewis–May–Steinberger, Equivariant stable homotopy theory, Definitions 8.1 (p. 277).
Catalogue: ht-def-homology-and-cohomology-theories-concentrated-between-two-fa. -/
def cohomologyConcentrated : Type _ := ShiftedHom (c ⊗ X) E n

end GSpectrum

end
