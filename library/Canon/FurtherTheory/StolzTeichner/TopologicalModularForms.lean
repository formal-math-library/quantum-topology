import Canon.AlgebraicGeometry.EllipticCurve.ModuliStack
import Canon.FurtherTheory.StolzTeichner.CohomologyRing
import Canon.FurtherTheory.StolzTeichner.ProjectiveSpace
import Canon.FurtherNotions.CommutativeRingSpectrum
import Mathlib.CategoryTheory.Localization.HasLocalization
import Mathlib.CategoryTheory.RepresentedBy

/-!
# Topological modular forms

The moduli stack of elliptic curves carries a sheaf `O^top` of commutative ring spectra on its étale
site, the derived structure sheaf. Its value on an elliptic curve `E → Spec R` is a periodic ring
spectrum `A` with `π₀A = R` and without homotopy in odd degrees, whose formal group `Spf A⁰(ℂP^∞)`
is the formal completion of `E`. The ring spectrum `TMF` of its global sections is the homotopy
limit of this sheaf.

## Main definitions

* `FurtherTheory.IsDerivedStructureSheaf`: the derived structure sheaf `O^top`.
* `FurtherTheory.IsTopologicalModularForms`: the ring spectrum `TMF` of topological modular forms.
* `FurtherTheory.TopologicalModularForms`: the type of the ring spectra `TMF`.
-/

open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.EllipticCurve FurtherNotions
open scoped MonObj

noncomputable section

namespace FurtherTheory

namespace TopologicalModularForms

universe w v u v' u'

/-- The ring spectrum `A` is weakly periodic: the products of classes in `π₂A` and `π₋₂A` generate
the unit ideal of `π₀A`. -/
def IsWeaklyPeriodic (A : CommutativeRingSpectrum) : Prop :=
  (1 : homotopyRing.obj A) ∈ AddSubgroup.closure {z | ∃ (m n : ℕ)
    (x : GenLoop (Fin (m + 2)) (A.obj.X m) (A.obj.base m))
    (y : GenLoop (Fin n) (A.obj.X (n + 2)) (A.obj.base (n + 2))),
    z = .ofLoop (by omega) (by omega) (A.obj.mulLoop x y)}

/-- Elements `x_m ∈ G(h(ℂPᵐ))` exhibit the subgroups `N(S) ⊆ G(S)` as the formal group
`Spf h(ℂP^∞)` of the contravariant functor `h` on spaces: `N(S)` is the increasing union of the sets
`Hom(h(ℂPᵐ), S)`, where `θ : h(ℂPᵐ) → S` stands for the image of `x_m` under `θ`, and the product
comes from the maps `ℂPᵐ × ℂPⁿ → ℂPᵐ⁺ⁿ`. -/
def IsFormalGroup {D : Type u} [Category.{v} D] (h : CompHaus.{0}ᵒᵖ ⥤ D) {G : D ⥤ GrpCat.{w}}
    (N : ∀ S, Subgroup (G.obj S)) (x : ∀ m, G.obj (h.obj (op (.of (ProjectiveSpace m))))) : Prop :=
  (∀ m, G.map (h.map (CompHausLike.ofHom _ (ProjectiveSpace.inclusion m)).op) (x (m + 1)) = x m) ∧
  (∀ S y, y ∈ N S ↔ ∃ m θ, G.map θ (x m) = y) ∧
  (∀ S m (θ θ' : h.obj (op (.of (ProjectiveSpace m))) ⟶ S),
    G.map θ (x m) = G.map θ' (x m) → θ = θ') ∧
  ∀ m n, G.map (h.map (CompHausLike.ofHom _ (ProjectiveSpace.mul m n)).op) (x (m + n)) =
    G.map (h.map (CompHausLike.ofHom _ ContinuousMap.fst).op) (x m) *
      G.map (h.map (CompHausLike.ofHom _ ContinuousMap.snd).op) (x n)

section

variable {R : CommRingCat.{0}}

/-- The points of the formal completion of a functor `G` from `R`-algebras to groups: the elements
of `G(S)` that become trivial in `G(K)` for every homomorphism from `S` to a field `K`. -/
def formalCompletion (G : Under R ⥤ GrpCat.{0}) (S : Under R) : Subgroup (G.obj S) where
  carrier := {x | ∀ (K : Under R) (θ : S ⟶ K), IsField K.right → G.map θ x = 1}
  one_mem' K θ _ := map_one _
  mul_mem' hx hy K θ hK := by rw [map_mul, hx K θ hK, hy K θ hK, one_mul]
  inv_mem' hx K θ hK := by rw [map_inv, hx K θ hK, inv_one]

/-- The points `S ↦ G(S)` of a group scheme `G` over `R`, as a functor on `R`-algebras. -/
def algebraPoints (G : Over (Spec R)) [GrpObj G] : Under R ⥤ GrpCat.{0} :=
  ((Over.opEquivOpUnder R).inverse ⋙ Over.post Scheme.Spec).rightOp ⋙ yonedaGrpObj G

/-- The cohomology rings `A⁰(K)` as algebras over a ring `R` with a homomorphism to `A⁰(pt)`. -/
def cohomologyAlgebra (A : CommutativeRingSpectrum)
    (i : R ⟶ (cohomologyRing.obj A).obj (op (.of PUnit))) : CompHaus.{0}ᵒᵖ ⥤ Under R :=
  (cohomologyRing.obj A).toUnder R
    (fun K => i ≫ (cohomologyRing.obj A).map
      (CompHausLike.ofHom _ (.const K.unop PUnit.unit)).op)
    fun g => by rw [Category.assoc, ← Functor.map_comp]; rfl

end

section

variable {C : Type u} [Category.{v} C] (W : MorphismProperty C) {J : Type u'} [Category.{v'} J]

variable (J) in
/-- The constant diagrams, as a functor from the homotopy category of `C` to that of `J ⥤ C`. -/
def constantDiagram : W.Localization ⥤ (W.functorCategory J).Localization :=
  Localization.lift (Functor.const J ⋙ (W.functorCategory J).Q)
    (fun _ _ f hf => Localization.inverts (W.functorCategory J).Q (W.functorCategory J)
      ((Functor.const J).map f) fun _ => hf) W.Q

/-- The cones over the diagram `F` up to homotopy: the maps from constant diagrams to `F` in the
homotopy category of `J ⥤ C`. -/
def homotopyCones (F : J ⥤ C) : W.Localizationᵒᵖ ⥤ Type max u u' v v' :=
  (constantDiagram W J).op ⋙ yoneda.obj ((W.functorCategory J).Q.obj F)

/-- `L` is a homotopy limit of the diagram `F`: in the homotopy categories, maps `X → L` correspond
naturally to maps from the constant diagram at `X` to `F`. -/
def IsHomotopyLimit (F : J ⥤ C) (L : C) : Prop :=
  Nonempty ((homotopyCones W F).RepresentableBy (W.Q.obj L))

/-- The class of a cone over the diagram `F`. -/
def classOfCone {F : J ⥤ C} (c : Cone F) : (homotopyCones W F).obj (op (W.Q.obj c.pt)) :=
  (Localization.fac _ _ W.Q).hom.app c.pt ≫ (W.functorCategory J).Q.map c.π

/-- The presheaf `F` is a homotopy sheaf on a site: for every covering sieve of `X`, the value
`F(X)` is the homotopy limit of the values on the sieve, by the restriction maps. -/
def IsHomotopySheaf (T : GrothendieckTopology J) (F : Jᵒᵖ ⥤ C) : Prop :=
  ∀ (X : J) (S : Sieve X), S ∈ T X → (homotopyCones W (S.arrows.diagram.op ⋙ F)).IsRepresentedBy
    (classOfCone W (F.mapCone S.arrows.cocone.op))

end

variable {R : CommRingCat.{0}}

/-- The commutative ring spectrum `A` is the elliptic cohomology theory of the elliptic curve
`E → Spec R`: its homotopy groups vanish in odd degrees, it is weakly periodic, the isomorphism `i`
identifies `R` with `π₀A`, and the maps `x : Spec A⁰(ℂPᵐ) → E` over `Spec R` identify the formal
group `Spf A⁰(ℂP^∞)` with the formal completion of `E` for its group law. -/
def IsEllipticCohomology (E : EllipticCurve R) (A : CommutativeRingSpectrum)
    (i : R ≅ (cohomologyRing.obj A).obj (op (.of PUnit)))
    (x : ∀ m, Over.mk (Spec.map (i.hom ≫ (cohomologyRing.obj A).map (CompHausLike.ofHom _
      (.const (ProjectiveSpace m) PUnit.unit)).op)) ⟶ E.obj.right) : Prop :=
  (∀ k : ℤ, Odd k → Subsingleton ((underlyingSpectrum.obj A).homotopyGroup k)) ∧
  IsWeaklyPeriodic A ∧
  ∀ [GrpObj E.obj.right], η[E.obj.right] = E.obj.hom →
    IsFormalGroup (cohomologyAlgebra A i.hom)
      (formalCompletion (algebraPoints (R := R) E.obj.right)) x

/-- The stable equivalences of commutative ring spectra. -/
def stableEquivalences : MorphismProperty CommutativeRingSpectrum :=
  SequentialSpectrum.weakEquivalences.inverseImage underlyingSpectrum

/-- The presheaf `F` of commutative ring spectra lifts the presheaf `O^h` of elliptic cohomology
theories: its value on a curve `E → Spec R` is the elliptic cohomology theory of `E` by the
isomorphism `i` and the maps `x`, which are natural in the curve. -/
def IsEllipticPresheaf (F : EtaleSite.{0}ᵒᵖ ⥤ CommutativeRingSpectrum)
    (i : structurePresheaf ≅ F ⋙ cohomologyRing ⋙ (evaluation _ _).obj (op (.of PUnit)))
    (x : ∀ (X : EtaleSite.{0}) (m : ℕ), Over.mk (Spec.map ((i.app (op X)).hom ≫
      (cohomologyRing.obj (F.obj (op X))).map (CompHausLike.ofHom _
        (.const (ProjectiveSpace m) PUnit.unit)).op)) ⟶ X.obj.E.obj.right) : Prop :=
  (∀ X, IsEllipticCohomology (R := X.obj.R) X.obj.E (F.obj (op X)) (i.app (op X)) (x X)) ∧
  ∀ (X Y : EtaleSite.{0}) (f : X ⟶ Y) (m : ℕ),
    Spec.map ((cohomologyRing.map (F.map f.op)).app (op (.of (ProjectiveSpace m)))) ≫
      (x Y m).left = (x X m).left ≫ f.hom.map

end TopologicalModularForms

open TopologicalModularForms

/-- The presheaf `F` of commutative ring spectra on the étale site is a derived structure sheaf
`O^top` of the moduli stack of elliptic curves: it lifts the presheaf `O^h` of elliptic cohomology
theories and is a homotopy sheaf.

See more: lurie-ec2 p.276, lurie-ec2 p.277
Convention: the sheaf is a strict functor to commutative orthogonal ring spectra; that it lifts `O^h` is said by natural identifications of `π₀` and of the formal group, which determine an elliptic cohomology theory; even periodic is meant weakly, `π₂` being an invertible and not always free module over `π₀`. -/
def IsDerivedStructureSheaf (F : EtaleSite.{0}ᵒᵖ ⥤ CommutativeRingSpectrum) : Prop :=
  (∃ i x, IsEllipticPresheaf F i x) ∧ IsHomotopySheaf stableEquivalences etaleTopology F

/-- The commutative ring spectrum `A` is the spectrum `TMF` of **topological modular forms**, the
global sections of the derived structure sheaf `O^top` of the moduli stack of elliptic curves: it is
the homotopy limit of the values of `O^top` on all elliptic curves of the étale site. The sheaf is
determined up to equivalence, and so is `TMF`: the ring spectra `TMF` are the global sections of
every such sheaf, and the ring spectra equivalent to one of them
(`FurtherTheory.IsTopologicalModularForms.tfae`).

See more: lurie-ec2 p.277, lurie-ec2 p.276
Convention: `E_∞`-rings are commutative orthogonal ring spectra, the sheaf is a strict functor, and the limit is the homotopy limit; that the sheaf is unique up to equivalence, a theorem of Goerss, Hopkins and Miller, is asked for. -/
def IsTopologicalModularForms (A : CommutativeRingSpectrum) : Prop :=
  ∃ O, IsDerivedStructureSheaf O ∧ (∀ F, IsDerivedStructureSheaf F → Nonempty
    ((stableEquivalences.functorCategory _).Q.obj F ≅
      (stableEquivalences.functorCategory _).Q.obj O)) ∧ IsHomotopyLimit stableEquivalences O A

/-- The commutative ring spectra `TMF` of **topological modular forms**. Any two are equivalent, and
they are the ring spectra that are equivalent to the limit of `O^top` over all curves of the étale
site, the limit being the right adjoint of the functor of constant diagrams on homotopy categories:
`FurtherTheory.TopologicalModularForms.exists_globalSections_eq_iff`.

See more: lurie-ec2 p.277
Convention: `TMF` is determined up to equivalence, so this is the type of all ring spectra that are `TMF`. -/
structure TopologicalModularForms where
  /-- The ring spectrum `TMF`. -/
  globalSections : CommutativeRingSpectrum
  isTopologicalModularForms : IsTopologicalModularForms globalSections

end FurtherTheory
