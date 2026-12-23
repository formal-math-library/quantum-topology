import Canon.ClassicalLanglands.BunBorel
import Canon.ClassicalLanglands.Curve
import Canon.ClassicalLanglands.Curve.CanonicalBundle
import Canon.ClassicalLanglands.Representation.Character
import Canon.ClassicalLanglands.TorsorBundle
import Canon.ClassicalLanglands.VectorBundle
import Canon.Lemmas.ClassicalLanglands.BunUnipotent.BorelPoints
import Canon.Lemmas.LanglandsTheory.Tori.BunPicard.InducedStack
import Canon.Lemmas.LanglandsStatement.Whittaker.RhoTorsorExists
import Canon.Lemmas.StatementNotions.InducedBundle.AffineGroup
import Canon.Lemmas.StatementNotions.RankOne
import Canon.SatakeTheory.CanonicalSquareRoot

/-!
# Identifications of a torus bundle with `ρ(ω)`

Let `T` be the maximal torus of a group with a Borel subgroup and let `θ` be a square root of the
canonical bundle `ω` of a curve.  The torus bundle `ρ(ω)` is induced from `θ` along the cocharacter
`2ρ`, the sum of the positive coroots.  For a simple root `α` its line is `θ ⊗ θ = ω`, as `α` is `2`
on `2ρ`.

## Main definitions

* `LanglandsStatement.rhoBundle`: the torus bundle `ρ(ω)`.
* `LanglandsStatement.RhoIdentification`: identifications of a torus bundle with `ρ(ω)`.
* `LanglandsStatement.RhoIdentification.IsRootIso`: the isomorphisms with `ω` at the simple roots.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry ClassicalLanglands
  HopfAlgebra LanglandsTheory.BunPicard SatakeTheory

namespace LanglandsStatement

variable {k : Type u} [Field k] {C : Over (Spec (CommRingCat.of k))}

/-- The section of the line of a character as a function on the torsor. -/
def lineFunction {Z : Type u} [AddCommGroup Z]
    {M : SchemeTorsor ((Spec (CommRingCat.of (AddMonoidAlgebra k Z))).asOver
      (Spec (CommRingCat.of k))) C} {α : Z} {U : C.left.Opens}
    (s : Γ(M.associatedBundle (FDComod.character k α), U)) : totalSections C.hom M.proj.left U :=
  TensorProduct.rid k _
    (show ClassicalLanglands.equivariantSections C.hom M.proj.left M.schemeAct M.schemeAct_proj
      (FDComod.character k α) U from s).1

/-- The multiplicative group over `k`. -/
abbrev multiplicativeGroupScheme (k : Type u) [Field k] : Over (Spec (CommRingCat.of k)) :=
  (Spec (CommRingCat.of (AddMonoidAlgebra k (ULift.{u} ℤ)))).asOver (Spec (CommRingCat.of k))

/-- The line bundle of a bundle of the multiplicative group. -/
abbrev bundleLine (M : SchemeTorsor (multiplicativeGroupScheme k) C) : C.left.Modules :=
  M.associatedBundle (FDComod.character k (ULift.up (1 : ℤ)))

variable [IsSmoothProjectiveCurve C.hom]

/-- A square root of the canonical bundle is the line of a bundle of the multiplicative group. -/
theorem exists_squareRootBundle (θ : CanonicalSquareRoot C.hom) :
    ∃ M : SchemeTorsor (multiplicativeGroupScheme k) C,
      Nonempty (bundleLine M ≅ θ.lineBundle.obj) := by
  obtain ⟨M, hM⟩ := SplitTorus.exists_pushoutTorsor (k := k)
    (AddEquiv.ulift : ULift.{u} ℤ ≃+ ℤ).toAddMonoidHom
    (StatementNotions.isLocallyFreeOfRank_one θ.lineBundle.property)
  exact ⟨M, ⟨(hM ⟨1⟩).some ≪≫ Scheme.Modules.tensorUnitIso _⟩⟩

/-- The bundle of the multiplicative group of the square root `θ`: the one whose line is `θ`.  It is
unique up to exactly one isomorphism that keeps the line. -/
def squareRootBundle (θ : CanonicalSquareRoot C.hom) :
    SchemeTorsor (multiplicativeGroupScheme k) C :=
  (exists_squareRootBundle θ).choose

/-- The line of the bundle of `θ` is `θ`. -/
def squareRootBundleLine (θ : CanonicalSquareRoot C.hom) :
    bundleLine (squareRootBundle θ) ≅ θ.lineBundle.obj :=
  (exists_squareRootBundle θ).choose_spec.some

variable [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]

/-- The cocharacter `2ρ` of the torus, the sum of the positive coroots. -/
def twoRho (P : BorelTorus k H X) : multiplicativeGroupScheme k ⟶ P.torusGroup :=
  (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainBialgHom k
    (AddEquiv.ulift.symm.toAddMonoidHom.comp (∑ᶠ l ∈ P.positiveCoroots, l) : X →+ ULift.{u} ℤ) :
      AddMonoidAlgebra k X →ₐ[k] AddMonoidAlgebra k (ULift.{u} ℤ)).toRingHom)).asOver _

instance (P : BorelTorus k H X) : IsMonHom (twoRho P) :=
  BorelTorus.isMonHom_algHomEquivSpec _

attribute [local instance] StatementNotions.isAffineHom_asOver StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver

/-- The torus bundle `ρ(ω)`: it is induced along the cocharacter `2ρ` from the bundle of the
multiplicative group of the square root `θ` of `ω`. -/
def rhoBundle (P : BorelTorus k H X) (θ : CanonicalSquareRoot C.hom) :
    SchemeTorsor P.torusGroup C :=
  inducedAlong (twoRho P) (squareRootBundle θ)

/-- An identification of the torus bundle `F` on `U` with the restriction `ρ(ω)|_U`: an isomorphism
of the two torus bundles.  Here `U` is an open of the curve, or of its product with a test scheme,
or any other scheme with a map `j` to the curve.  The bundle `ρ(ω)` is induced along the cocharacter
`2ρ` from the square root `θ` of the canonical bundle `ω`.

See more: gaitsgory-outline-gl2 p.42
Convention: the restriction to U is the inverse image along j; U is any scheme over the curve, in the source an open of its product with a test scheme, and by default the curve itself; the group is any affine group with a Borel subgroup and a torus in it, in the source a reductive one. -/
structure RhoIdentification (P : BorelTorus k H X) (θ : CanonicalSquareRoot C.hom)
    {U : Over (Spec (CommRingCat.of k))} (F : SchemeTorsor P.torusGroup U)
    (j : U ⟶ C := by exact 𝟙 _) where
  /-- The isomorphism of `F` with the restriction of `ρ(ω)`. -/
  iso : F ≅ (rhoBundle P θ).pullback j

namespace RhoIdentification

variable {P : BorelTorus k H X} {θ : CanonicalSquareRoot C.hom} {F : SchemeTorsor P.torusGroup C}
  (i : RhoIdentification P θ F)

/-- The map from the bundle of the square root to `F`, equivariant along `2ρ`, that determines an
identification of `F`. -/
def map : (squareRootBundle θ).tot ⟶ F.tot :=
  ((rhoBundle P θ).isPullback_pullbackFst (𝟙 C)).lift
      (toInducedAlong (twoRho P) (squareRootBundle θ)) (squareRootBundle θ).proj
      ((toInducedAlong_proj _ _).trans (Category.comp_id _).symm) ≫
    i.iso.inv.hom

/-- The map lies over the curve. -/
theorem map_proj : i.map ≫ F.proj = (squareRootBundle θ).proj := by
  rw [map, Category.assoc, SchemeTorsor.Hom.hom_proj]
  exact IsPullback.lift_snd _ _ _ _

/-- A function on the torus bundle pulled back to the bundle of the square root. -/
def pull (U : C.left.Opens) :
    totalSections C.hom F.proj.left U →ₐ[k] totalSections C.hom (squareRootBundle θ).proj.left U :=
  overMap i.map.left
    (by rw [Over.w F.proj, Over.w i.map]; exact (Over.w (squareRootBundle θ).proj).symm)
    (by rw [← Scheme.Hom.comp_preimage, ← Over.comp_left, i.map_proj])

/-- `κ` is the isomorphism of the line `L_α` of a simple root with `ω` that the identification
gives.  As `α` is `2` on `2ρ`, the product of two sections `u` and `v` of the square root, functions
on its bundle, comes from a section of `L_α`; this section corresponds to `u ⊗ v` in `ω`. -/
def IsRootIso {α : X}
    (κ : F.associatedBundle (FDComod.character k α) ≅ Scheme.canonicalBundle C.hom) : Prop :=
  ∀ (U : C.left.Opens) (u v : Γ(bundleLine (squareRootBundle θ), U)),
    i.pull U (lineFunction (κ.inv.app U (θ.iso.hom.app U (Scheme.Modules.tmul
      ((squareRootBundleLine θ).hom.app U u) ((squareRootBundleLine θ).hom.app U v))))) =
      lineFunction u * lineFunction v

end RhoIdentification

/-- The identification of the torus bundle `F` with `ρ(ω)`: a square root and an identification are
fixed for every `F` that has any. -/
def rhoIdentification (P : BorelTorus k H X) (F : SchemeTorsor P.torusGroup C)
    [h : Nonempty (Σ θ, RhoIdentification P θ F)] : RhoIdentification P h.some.1 F :=
  h.some.2

end LanglandsStatement

end
