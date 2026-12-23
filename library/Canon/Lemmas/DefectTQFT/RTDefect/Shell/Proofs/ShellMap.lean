/-
The maps of the shells of a decorated sphere in a Reshetikhin–Turaev theory.
-/
import Canon.DefectTQFT.RT.Theory
import Canon.Lemmas.ComplementaryLemmas.RTDefect.MappingCylinder
import Canon.Lemmas.ComplementaryLemmas.RTDefect.WallMotion
import Canon.Lemmas.DefectTQFT.RTDefect.MapBraid.BraidMap
import Canon.Lemmas.DefectTQFT.RTDefect.MapBraid.Sides
import Canon.Lemmas.FurtherNotions.RTDefect.CommutingStrands
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Sphere.WordSphere

/-!
# The maps of the shells of a decorated sphere

A map `f` of a decorated sphere to itself has a shell `H_f`, the cylinder over the sphere with its
outer end read through `f`.  A Reshetikhin–Turaev theory `Z` sees the walls of the cylinder as
strands of their algebras, and its lines as ribbons, which the map turns and braids.

## Main definitions

* `DefectTQFT.RTDefect.rowSphere V`: the sphere with a row of punctures.
* `DefectTQFT.RTDefect.rowState Z M V u`: the states of this sphere.
* `DefectTQFT.RTDefect.MovesLike β g`: a diffeomorphism moves the punctures like a braid.
* `DefectTQFT.RTDefect.IsShellMap`: the map `Z(H_f)` of a decorated sphere.
-/

open CategoryTheory MonoidalCategory BordismB BordismPresentation.ModularFunctor DGGPR TensorCat
open ComplementaryLemmas.RTDefect FurtherNotions.RTDefect
open Braid (BraidGroup)
open scoped Manifold ContDiff Topology

noncomputable section

universe v u

namespace DefectTQFT.RTDefect

section Row

variable {C : Type u}

/-- The sphere with a row of positive punctures of the colours `V`. -/
def rowSphere {N : ℕ} (V : Fin N → C) : DecoratedSurface C :=
  faceSphere (RibbonDiagramB.boundary (wordRow (List.ofFn V)))

/-- The sphere with a row of `N` punctures is the plane with infinity, with the punctures at
`0, 1, …`. -/
def rowChart (N : ℕ) : OnePoint ℂ ≃ₜ (ClosedOrientedManifold.sphere 2).carrier :=
  (((Homeomorph.mulLeft₀ 2 two_ne_zero).trans
    (wordPlacement N).planeHomeo).onePointCongr).trans sphereModel

/-- The diffeomorphism `g` of the sphere moves a row of punctures like the braid `β`: it is isotopic
to a product of half twists, one for each letter of a word for `β`, and near the punctures the
isotopy is constant. It then acts on the loops around the punctures, and on the paths to them, like
`β` (`DefectTQFT.RTDefect.MovesLike.exists_path`). -/
def MovesLike {N : ℕ} (β : BraidGroup N)
    (g : (ClosedOrientedManifold.sphere 2).carrier → (ClosedOrientedManifold.sphere 2).carrier) :
    Prop :=
  ∃ w, FreeGroup.lift BraidGroup.σ w = β ∧
    ∃ H : C(unitInterval × (ClosedOrientedManifold.sphere 2).carrier,
        (ClosedOrientedManifold.sphere 2).carrier),
      (∀ t, Function.Bijective fun x => H (t, x)) ∧
      (∀ z, H (0, rowChart N z) = rowChart N ((exchangeWord N w).onePointCongr z)) ∧
      (∀ x, H (1, x) = g x) ∧
      ∀ j : Fin N, ∀ᶠ x in 𝓝 (rowChart N (j : ℂ)), ∀ t, H (t, x) = H (0, x)

variable [Category.{v} C] [MonoidalCategory C]

theorem tensorWord_eq_chargeTensor : ∀ L : List C, tensorWord L = Anyon.chargeTensor L
  | [] => rfl
  | V :: L => congrArg (V ⊗ ·) (tensorWord_eq_chargeTensor L)

variable [RightRigidCategory C]

theorem obj_wordRow_ofFn {N : ℕ} (V : Fin N → C) :
    RibbonDiagramB.obj (wordRow (List.ofFn V)) = Anyon.chargeObj V :=
  (obj_wordRow _).trans (tensorWord_eq_chargeTensor _)

variable {k : Type v} [Field k] [BraidedCategory C] [Preadditive C] [Linear k C] {θ : 𝟭 C ≅ 𝟭 C}
  {D : k} (Z : RTTheory k θ D) (M : CGP.UnitBall.Model)

/-- The state of a morphism `u` on the sphere with a row of punctures: the vector of the solid ball
in which `u` is a coupon from which straight lines lead to the punctures. -/
def rowState {N : ℕ} (V : Fin N → C) (u : 𝟙_ C ⟶ Anyon.chargeObj V) : Z.obj (rowSphere V) :=
  fillingVector Z.map Z.unit
    (drawnBall M (couponDrawing (.id _) (u ≫ eqToHom (obj_wordRow_ofFn V).symm)))

end Row

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  {P : ∀ i j, FoldedProduct k (θ i) (θ j)}
  {E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a)}
  {d : SphereDrawing P E} {left right : ℕ} {back : ∀ b, Fin (d.marks b).length → ℕ}
  [LeftRigidCategory (regionProduct E d.regions).carrier]

open MappingCylinder

variable (d) in
/-- The sphere `d` with its strands as punctures, in the order on the equator. -/
abbrev strandSphere : DecoratedSurface (regionProduct E d.regions).carrier :=
  rowSphere fun i => endObj StrandLabel.obj (ends d i)

variable {D : k} (Z : RTTheory k (regionProduct E d.regions).twist D) (M : CGP.UnitBall.Model)

/-- The state of a morphism from the lower to the upper row of strands. -/
def strandState (f : (orderedTensor fun i => (d.strand false i).obj) ⟶
    orderedTensor fun i => (d.strand true i).obj) : Z.obj (strandSphere d) :=
  rowState Z M _ (equatorEquiv d f)

/-- The map `φ` is the map `Z(H_f)` of the shell of a map `f` of the decorated sphere `d`.

The shell is the cylinder over the sphere with its outer end read through `f`, which carries
punctures to punctures.  Its walls add the strands `ps` of their algebras, as in `PointLabel`.  The
map turns the strands at the punctures by `ρ` and braids them by `β`.  So after the turns `φ` is the
map of the mapping cylinder of a diffeomorphism `g` that moves the punctures like `β`.  The choices
do not matter: `f` has only one map (`DefectTQFT.RTDefect.IsShellMap.unique`).  If there are
punctures, this is the map under `Z` of every ribbonisation of the shell
(`DefectTQFT.RTDefect.IsPuncturedRibbonisation.isShellMap`). -/
def IsShellMap (h : IsEquator d left right back) (f : d.sphere.Space ≃ₜ d.sphere.Space)
    (φ : Z.obj (strandSphere d) ⟶ Z.obj (strandSphere d)) : Prop :=
  ∃ (β : BraidGroup (size d.marks)) (π : Equiv.Perm (Puncture d.marks)) (r : Puncture d.marks → ℤ)
    (ρ : ∀ b i, (d.strand b i).obj ≅ (d.strand b i).obj) (ps : List (Module.End k _))
    (g : (strandSphere d).surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ (strandSphere d).surface.carrier)
    (ψ : Z.obj (strandSphere d) ⟶ Z.obj (strandSphere d)),
    HasRibbonBraid h f β π r ∧ (∀ b i, (d.strand b i).IsTurn (r ⟨b, i⟩) (ρ b i)) ∧
      (∀ p, p ∈ ps ↔ IsPieceStrand h.toEquatorialSphere p) ∧
      MovesLike β g ∧ IsCylinderOperator Z.map g ψ ∧
      ∀ u, φ.hom (strandState Z M u) = ψ.hom (strandState Z M
        (orderedTensorHom (fun i => (ρ false i).inv) ≫ ps.prod u ≫
          orderedTensorHom fun i => (ρ true i).hom))

end DefectTQFT.RTDefect

end
