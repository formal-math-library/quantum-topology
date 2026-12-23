import Canon.AlgebraicGeometry.EllipticCurve.ModuliStack
import Canon.AlgebraicGeometry.Group.PDivisible.AbelianScheme
import Canon.AlgebraicGeometry.Spectral.FlatRingMap
import Canon.AlgebraicTopology.Quasicategory.CommMon
import Canon.FurtherTheory.StolzTeichner.HomotopyRing

/-!
# Elliptic curves over ring spectra

A derived scheme is a space with a presheaf `O` of commutative ring spectra whose homotopy group
`π₀O` is the structure sheaf of an ordinary scheme, its underlying scheme, and whose other homotopy
groups are quasi-coherent. A commutative group scheme over a ring spectrum `A` is a functor from
lattices to derived schemes that are flat over `A`, with `Λ ↦ Hom(Λ, G)` in mind. It is an elliptic
curve if its underlying scheme over `π₀A` is one.

## Main definitions

* `AlgebraicGeometry.Spectral.ClassicalShadow`: the scheme underlying a derived scheme.
* `ComplementaryLemmas.SpectralScheme`: derived schemes.
* `ComplementaryLemmas.SpectralScheme.commGroups`: commutative group schemes over ring spectra.
-/

open CategoryTheory Limits Opposite TopologicalSpace FurtherNotions AlgebraicGeometry MonoidalCategory

noncomputable section

namespace ComplementaryLemmas.SpectralScheme

/-- The ringed space of a scheme. -/
abbrev ringedSpace : Scheme.{0} ⥤ PresheafedSpace.{_, _, 0} CommRingCat.{0} :=
  Scheme.forgetToLocallyRingedSpace ⋙ LocallyRingedSpace.forgetToSheafedSpace ⋙
    SheafedSpace.forgetToPresheafedSpace

/-- For a map `c` from a scheme to a ringed space: the open set `W` is not empty, and its preimage
is an affine open set of the scheme. -/
def IsAffineFor {X : Scheme.{0}} {Y : PresheafedSpace.{_, _, 0} CommRingCat.{0}}
    (c : ringedSpace.obj X ⟶ Y) (W : Opens Y) : Prop :=
  (W : Set Y).Nonempty ∧ IsAffineOpen ((Opens.map c.base).obj W)

end ComplementaryLemmas.SpectralScheme

open ComplementaryLemmas.SpectralScheme

/-- The ordinary scheme `X₀` underlying a derived scheme, given by a space `T` with a presheaf `O`
of `E_∞`-rings. It comes with a map to the ringed space `(T, π₀O)`. The open sets of `T` with affine
preimage in `X₀` form a basis. On each of them `π₀O` is the ring of functions of `X₀`, and the
restriction maps of `O` between them are flat, so that the other homotopy groups of `O` are
quasi-coherent.

See more: lurie-elliptic-survey p.15, lurie-ec1 p.20
Convention: only the values of `O` on these open sets matter, so no sheaf condition is asked; the topology of `T` may be coarser than the one of `X₀`, so that `O` can be given on fewer open sets, for example on a single affine one. -/
structure AlgebraicGeometry.Spectral.ClassicalShadow
    (T : PresheafedSpace.{_, _, 0} CommutativeRingSpectrum) where
  /-- The scheme `X₀`. -/
  scheme : Scheme.{0}
  /-- The map from `X₀` to `(T, π₀O)`. -/
  comparison : ringedSpace.obj scheme ⟶ homotopyRing.mapPresheaf.obj T
  isBasis : Opens.IsBasis {W | IsAffineFor comparison W}
  isIso_app (W : Opens T) : IsAffineFor comparison W → IsIso (comparison.c.app (op W))
  isFlatMap_map {V W : Opens T} (i : V ⟶ W) : IsAffineFor comparison V →
    IsAffineFor comparison W → IsFlatMap (T.presheaf.map i.op)

open AlgebraicGeometry.Spectral

namespace ComplementaryLemmas

/-- A derived scheme: a space with a presheaf of `E_∞`-rings, and its underlying ordinary scheme.

See more: lurie-elliptic-survey p.15
Convention: the presheaf stands for the sheaf that it generates; that it is locally equivalent to `Spec A` is said by the underlying scheme, for the values on open sets with affine preimage there. -/
structure SpectralScheme where
  /-- The space with its presheaf. -/
  space : PresheafedSpace.{_, _, 0} CommutativeRingSpectrum
  /-- The underlying scheme. -/
  shadow : ClassicalShadow space

namespace SpectralScheme

/-- The underlying scheme, the space and the map between them. -/
def toComma (X : SpectralScheme) : Comma ringedSpace homotopyRing.mapPresheaf where
  left := X.shadow.scheme
  right := X.space
  hom := X.shadow.comparison

/-- A map of derived schemes is a map of the spaces with their presheaves together with a map of the
underlying schemes. -/
instance : Category.{0} SpectralScheme := inferInstanceAs (Category (InducedCategory _ toComma))

/-- The underlying scheme of a derived scheme. -/
abbrev scheme : SpectralScheme ⥤ Scheme.{0} := inducedFunctor toComma ⋙ Comma.fst _ _

/-- The space of a derived scheme, with its presheaf. -/
abbrev toSpace : SpectralScheme ⥤ PresheafedSpace.{_, _, 0} CommutativeRingSpectrum :=
  inducedFunctor toComma ⋙ Comma.snd _ _

/-- The value `Γ(X)` of the presheaf of a derived scheme `X` on the whole space. -/
abbrev functions : SpectralScheme ⥤ CommutativeRingSpectrumᵒᵖ :=
  toSpace ⋙ PresheafedSpace.Γ.rightOp

/-- The scheme `Spec π₀Γ(X)`. -/
abbrev specFunctions : SpectralScheme ⥤ Scheme.{0} :=
  functions ⋙ homotopyRing.op ⋙ Scheme.Spec

/-- The map from the underlying scheme of `X` to `Spec π₀Γ(X)`. -/
def toSpec : scheme ⟶ specFunctions where
  app X := X.shadow.scheme.toSpecΓ ≫ Spec.map (X.shadow.comparison.c.app (op ⊤))
  naturality X Y f := by
    have h : Y.shadow.comparison.c.app (op ⊤) ≫ (scheme.map f).appTop =
        homotopyRing.map (f.hom.right.c.app (op ⊤)) ≫ X.shadow.comparison.c.app (op ⊤) :=
      (PresheafedSpace.congr_app f.hom.w (op ⊤)).trans
        ((congrArg (_ ≫ ·) (CategoryTheory.Functor.map_id _ _)).trans (Category.comp_id _))
    refine (Scheme.toSpecΓ_naturality_assoc _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    exact congrArg (_ ≫ ·) ((Spec.map_comp _ _).symm.trans
      ((congrArg Spec.map h).trans (Spec.map_comp _ _)))

section

variable {J : Type*} [Category* J] {z : J} (hz : IsTerminal z) (X : J ⥤ SpectralScheme)

/-- The underlying schemes of a diagram `X` of derived schemes over the base `X(z)`, where `z` is a
terminal object, as schemes over `Spec π₀A` with `A = Γ(X(z))`. -/
def overBase : J ⥤ Over (Spec (homotopyRing.obj (functions.obj (X.obj z)).unop)) :=
  (X ⋙ scheme).toOver _ (fun j => scheme.map (X.map (hz.from j)) ≫ toSpec.app (X.obj z))
    fun {i j} f => by
      have h : X.map f ≫ X.map (hz.from j) = X.map (hz.from i) := by
        rw [← X.map_comp, hz.comp_from]
      exact (scheme.map_comp_assoc _ _ _).symm.trans (congrArg (fun g => scheme.map g ≫ _) h)

/-- The derived schemes of the diagram are flat over the base: the maps from `Γ(X(z))` to the values
on affine open sets are flat. -/
def IsFlatOverBase : Prop :=
  ∀ (j : J) (W : Opens (X.obj j).space) (_ : IsAffineFor (X.obj j).shadow.comparison W), IsFlatMap
    ((functions.map (X.map (hz.from j))).unop ≫ (X.obj j).space.presheaf.map W.leTop.op)

end

/-- The lattice `ℤⁿ`. -/
abbrev lattice (n : ℕ) : AbLattice.{0}ᵒᵖ :=
  op ⟨AddCommGrpCat.of (Fin n → ℤ), n, ⟨AddEquiv.refl _⟩⟩

/-- The lattice `0` has a single homomorphism to each lattice. -/
def isTerminalLattice : IsTerminal (lattice 0) :=
  IsTerminal.ofUniqueHom (fun _ => (ObjectProperty.homMk 0).op) fun _ f =>
    Quiver.Hom.unop_inj (ObjectProperty.hom_ext _ (AddCommGrpCat.hom_ext
      (AddMonoidHom.ext fun x => (congrArg f.unop.hom.hom
        (Subsingleton.elim (α := Fin 0 → ℤ) x 0)).trans (map_zero _))))

/-- Each lattice has a single homomorphism to the lattice `0`. -/
def isInitialLattice : IsInitial (lattice 0) :=
  IsInitial.ofUniqueHom (fun _ => (ObjectProperty.homMk 0).op) fun _ _ =>
    Quiver.Hom.unop_inj (ObjectProperty.hom_ext _ (AddCommGrpCat.hom_ext
      (AddMonoidHom.ext fun _ => Subsingleton.elim (α := Fin 0 → ℤ) _ _)))

/-- The commutative group schemes over `E_∞`-rings `A`, as functors `X` on lattices. The derived
scheme `X(0)` is the base `Spec A`, all values are flat over it, and `X` sends direct sums of
lattices to fibre products over it. The group scheme itself is `X(ℤ)`, and `X(Λ)` stands for the
scheme of homomorphisms from `Λ` to it.

See more: lurie-elliptic-survey p.17, lurie-ec1 p.11
Convention: a commutative group object is given as a functor on lattices, not by its functor of points; since the values are flat, fibre products are those of the underlying schemes. -/
def commGroups : ObjectProperty (AbLattice.{0}ᵒᵖ ⥤ SpectralScheme) := fun X =>
  IsFlatOverBase isTerminalLattice X ∧ PreservesFiniteProducts (overBase isTerminalLattice X)

/-- The underlying scheme of the base of a commutative group scheme over `A` is `Spec π₀A`. -/
def baseIso {X : AbLattice.{0}ᵒᵖ ⥤ SpectralScheme} (h : commGroups X) :
    𝟙_ (Over (Spec (homotopyRing.obj (functions.obj (X.obj (lattice 0))).unop))) ≅
      (overBase isTerminalLattice X).obj (lattice 0) :=
  haveI := h.2
  SemiCartesianMonoidalCategory.isTerminalTensorUnit.uniqueUpToIso
    (isTerminalLattice.isTerminalObj (overBase isTerminalLattice X) _)

theorem baseIso_naturality {X Y : AbLattice.{0}ᵒᵖ ⥤ SpectralScheme} (hX : commGroups X)
    (hY : commGroups Y) (f : X ⟶ Y) : (baseIso hX).hom.left ≫ scheme.map (f.app (lattice 0)) =
      specFunctions.map (f.app (lattice 0)) ≫ (baseIso hY).hom.left := by
  have key {Z : AbLattice.{0}ᵒᵖ ⥤ SpectralScheme} (h : commGroups Z) :
      toSpec.app (Z.obj (lattice 0)) = (baseIso h).inv.left := by
    refine Eq.trans ?_ ((Over.w (baseIso h).inv).symm.trans (Category.comp_id _))
    refine ((congrArg (fun g => scheme.map g ≫ _) ?_).trans
      ((congrArg (· ≫ _) (scheme.map_id _)).trans (Category.id_comp _))).symm
    exact (congrArg Z.map (isTerminalLattice.hom_ext _ _)).trans (Z.map_id _)
  have h := toSpec.naturality (f.app (lattice 0))
  rw [key hX, key hY] at h
  exact (Iso.eq_inv_comp ((Over.forget _).mapIso (baseIso hX))).1
    (((Iso.comp_inv_eq ((Over.forget _).mapIso (baseIso hY))).1 h).trans (Category.assoc _ _ _))

/-- The underlying scheme of a commutative group scheme `X(ℤ)` over `A`, as a scheme over `π₀A` with
its zero section. -/
def pointedScheme {X : AbLattice.{0}ᵒᵖ ⥤ SpectralScheme} (h : commGroups X) :
    Under (𝟙_ (Over (Spec (homotopyRing.obj (functions.obj (X.obj (lattice 0))).unop)))) :=
  Under.mk ((baseIso h).hom ≫ (overBase isTerminalLattice X).map (isInitialLattice.to (lattice 1)))

/-- Each finite based set has a single based map to the point. -/
def isTerminalSkel : IsTerminal (show FinBasedSet.Skel from (0 : ℕ)) :=
  IsTerminal.ofUniqueHom
    (fun _ => InducedCategory.homMk (ObjectProperty.homMk ⟨fun _ => none, rfl⟩))
    fun _ _ => InducedCategory.hom_ext (ObjectProperty.hom_ext _ (Pointed.Hom.ext
      (funext fun _ => Subsingleton.elim (α := Option (Fin 0)) _ _)))

end SpectralScheme

end ComplementaryLemmas

open ComplementaryLemmas

namespace AlgebraicGeometry.Spectral.ClassicalShadow

/-- A commutative group scheme over a ring spectrum `A` is an abelian scheme if its underlying
scheme over `π₀A` is one. The group law is the one whose unit is the zero section.

See more: lurie-elliptic-survey p.35 -/
def IsAbelianScheme : ObjectProperty (AbLattice.{0}ᵒᵖ ⥤ SpectralScheme) := fun X =>
  ∃ (h : commGroups X) (g : GrpObj (pointedScheme h).right), g.one = (pointedScheme h).hom ∧
    AlgebraicGeometry.IsAbelianScheme (pointedScheme h).right

/-- The strict abelian varieties of dimension `g` over ring spectra.

See more: lurie-ec1 p.20
Convention: they are asked to be smooth, not geometrically reduced, which is the same for group schemes; the dimension is the relative dimension. -/
def strictAbelianVarietiesOfDim (g : ℕ) : ObjectProperty (AbLattice.{0}ᵒᵖ ⥤ SpectralScheme) :=
  fun X => IsAbelianScheme X ∧
    SmoothOfRelativeDimension g ((overBase isTerminalLattice X).obj (lattice 1)).hom

/-- The strict elliptic curves over ring spectra: the strict abelian varieties of dimension one.

See more: lurie-ec1 p.20, lurie-elliptic-survey p.27 -/
def strictEllipticCurves : ObjectProperty (AbLattice.{0}ᵒᵖ ⥤ SpectralScheme) :=
  strictAbelianVarietiesOfDim 1

/-- The abelian varieties of dimension `g` over ring spectra, as functors `X` on finite based sets.
The derived scheme `X(0₊)` is the base, all values are flat over it, and `X(n₊)` is the `n`-fold
fibre product of `X(1₊)` over it. The abelian variety itself is `X(1₊)`.

See more: lurie-ec1 p.20
Convention: they are asked to be smooth, not geometrically reduced, which is the same for group schemes; the dimension is the relative dimension. -/
def abelianVarietiesOfDim (g : ℕ) : ObjectProperty (FinBasedSet.Skel ⥤ SpectralScheme) := fun X =>
  let Y := overBase isTerminalSkel X
  let p := (Y.obj (show FinBasedSet.Skel from (1 : ℕ))).hom
  IsFlatOverBase isTerminalSkel X ∧
    (∀ n : ℕ, Nonempty (IsLimit (Fan.mk _ fun i => Y.map (FinBasedSet.rho n i)))) ∧
      IsProper p ∧ SmoothOfRelativeDimension g p ∧ GeometricallyConnected p

/-- The elliptic curves over ring spectra: the abelian varieties of dimension one.

See more: lurie-ec1 p.20 -/
def ellipticCurves : ObjectProperty (FinBasedSet.Skel ⥤ SpectralScheme) :=
  abelianVarietiesOfDim 1

end AlgebraicGeometry.Spectral.ClassicalShadow
