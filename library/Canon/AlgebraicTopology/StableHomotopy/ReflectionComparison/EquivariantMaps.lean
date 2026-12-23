import Canon.AlgebraicTopology.StableHomotopy.MadsenTillmann
import Canon.AlgebraicTopology.StableHomotopy.ReflectionComparison.AndersonSpectrum
import Canon.AlgebraicTopology.StableHomotopy.SignTwist
import Canon.CobordismLurie.Equivariant
import Canon.CobordismProgram.SpectrumMaps
import Canon.Lemmas.HigherCat.DiscreteAction
import Canon.Lemmas.StableHomotopy.ActMap
import Canon.Lemmas.StableHomotopy.ShiftOne

/-!
# Spaces of equivariant maps and Hermitian theories

The space of maps between two `ℤ/2`-spectra is the space of homotopy fixed points of the space of
maps between the underlying spectra, on which the group acts by conjugation. Hermitian theories with
symmetry type `(G, ρ)` are the equivariant maps from `Σᵏ MTG`, with the trivial action, to
`A^γ ∧ S^{σ-1}`, for `A = Σ^{n+1} Iℤ(1)`.

## Main definitions

* `FurtherNotions.TheorySpaces.equivariantMaps X Y`: the space `Map_{ℤ/2}(X, Y)`.
* `FurtherNotions.TheorySpaces.hermitianTheories n ρ`: the space `I_n(G, ρ)^Hermitian` of Definition 8.3
  of Freed–Hopkins.
-/

universe u

open CategoryTheory MonoidalCategory Opposite HigherCat CobordismProgram

noncomputable section

/-- The target `Σ^{n+1} J` of theories of dimension `n`, for `J` the spectrum `Iℤ(1)`. -/
abbrev Supplements.dimensionTarget (n : ℕ) (J : SequentialSpectrum.{0}) : SequentialSpectrum.{0} :=
  SequentialSpectrum.suspension^[n + 1] J

namespace FurtherNotions.TheorySpaces

section Functor

variable {C D E : Type*} [Category C] [Category D] [Category E] (F : Cᵒᵖ ⥤ D ⥤ E)

/-- The map that a bifunctor, contravariant in the first variable, makes of a pair of maps. -/
def bimap {x x' : C} {y y' : D} (a : x' ⟶ x) (b : y ⟶ y') :
    (F.obj (op x)).obj y ⟶ (F.obj (op x')).obj y' :=
  (F.map a.op).app y ≫ (F.obj (op x')).map b

theorem bimap_id (x : C) (y : D) : bimap F (𝟙 x) (𝟙 y) = 𝟙 _ := by
  simp [bimap]

theorem bimap_comp {x x' x'' : C} {y y' y'' : D} (a : x' ⟶ x) (a' : x'' ⟶ x') (b : y ⟶ y')
    (b' : y' ⟶ y'') : bimap F (a' ≫ a) (b ≫ b') = bimap F a b ≫ bimap F a' b' := by
  simp [bimap]

end Functor

/-- The action of a discrete group on a simplicial set given by automorphisms. -/
abbrev discreteModObj {G : Type u} [Monoid G] {Y : SSet.{u}} (a : G → (Y ⟶ Y)) (h1 : a 1 = 𝟙 Y)
    (hmul : ∀ g h, a (g * h) = a h ≫ a g) : ModObj (discreteSSet G) Y where
  smul :=
    { app := fun n => ↾fun x => (a (discreteSSet.toPoint x.1)).app n x.2
      naturality := fun n m θ => by
        ext x
        exact ConcreteCategory.congr_hom ((a (discreteSSet.toPoint x.1)).naturality θ) x.2 }
  one_smul := by
    ext n x
    exact congrArg (fun f : Y ⟶ Y => f.app n x.2) h1
  mul_smul := by
    ext n x
    exact congrArg (fun f : Y ⟶ Y => f.app n x.2)
      (hmul (discreteSSet.toPoint x.1.1) (discreteSSet.toPoint x.1.2))

theorem actMap_one (X : GSpectrum.{0} ℤˣ) : X.actMap 1 = 𝟙 X.toSequentialSpectrum :=
  SequentialSpectrum.hom_ext fun n x => X.act_one n x

theorem actMap_mul (X : GSpectrum.{0} ℤˣ) (g h : ℤˣ) :
    X.actMap (g * h) = X.actMap h ≫ X.actMap g :=
  SequentialSpectrum.hom_ext fun n x => X.act_mul n g h x

/-- The space of maps between the spectra under two `ℤ/2`-spectra, on which the group acts by
conjugation. -/
def conjugationMaps (X Y : GSpectrum.{0} ℤˣ) : SSet.{0} :=
  spectrumMaps X.toSequentialSpectrum Y.toSequentialSpectrum

variable (X Y : GSpectrum.{0} ℤˣ)

/-- Conjugation by a group element `g`: a map `f` goes to `g ∘ f ∘ g⁻¹`. -/
def conjugation (g : ℤˣ) : conjugationMaps X Y ⟶ conjugationMaps X Y :=
  bimap spectrumMapsFunctor (X.actMap g⁻¹) (Y.actMap g)

theorem conjugation_one : conjugation X Y 1 = 𝟙 _ := by
  rw [conjugation, inv_one, actMap_one, actMap_one]
  exact bimap_id _ _ _

theorem conjugation_mul (g h : ℤˣ) :
    conjugation X Y (g * h) = conjugation X Y h ≫ conjugation X Y g := by
  rw [conjugation, mul_inv_rev, actMap_mul, actMap_mul]
  exact bimap_comp _ _ _ _ _

instance : ModObj (discreteSSet ℤˣ) (conjugationMaps X Y) :=
  discreteModObj (conjugation X Y) (conjugation_one X Y) (conjugation_mul X Y)

/-- The derived space `Map_{ℤ/2}(X, Y) = Map(X, Y)^{hℤ/2}` of maps between two `ℤ/2`-spectra: the
homotopy fixed points of the space of maps between the underlying spectra, on which the group acts
by conjugation. Its components are the maps in the homotopy category of `ℤ/2`-spectra
(`FurtherNotions.TheorySpaces.equivariantClassesEquiv_map`).

See more: freed-hopkins-reflection-positivity-invertible-phases p.44
Convention: the group is `G = ℤ/2`, the source's case, as the units `±1` of `ℤ`; homotopy fixed points are the equivariant maps from the universal space of the discrete group; `Map(X, Y)` is the derived space `spectrumMaps`, whose points need not be strict maps. -/
def equivariantMaps : SSet.{0} :=
  homotopyFixedPoints (discreteSSet ℤˣ) (conjugationMaps X Y)

variable {X Y} {X' Y' : GSpectrum.{0} ℤˣ}

/-- The map of spaces of maps that equivariant maps of the sources and of the targets induce. -/
def conjugationMap (f : X' ⟶ X) (h : Y ⟶ Y') : conjugationMaps X Y ⟶ conjugationMaps X' Y' :=
  bimap spectrumMapsFunctor f.hom h.hom

theorem conjugation_comp (f : X' ⟶ X) (h : Y ⟶ Y') (g : ℤˣ) :
    conjugation X Y g ≫ conjugationMap f h = conjugationMap f h ≫ conjugation X' Y' g := by
  refine (bimap_comp _ _ _ _ _).symm.trans (Eq.trans ?_ (bimap_comp _ _ _ _ _))
  congr 1
  · exact SequentialSpectrum.hom_ext fun n x => (f.hom_act n g⁻¹ x).symm
  · exact SequentialSpectrum.hom_ext fun n x => h.hom_act n g x

instance (f : X' ⟶ X) (h : Y ⟶ Y') : IsModHom (discreteSSet ℤˣ) (conjugationMap f h) :=
  (isModHom_iff_smulApp _ _ _ _).2 fun n g x =>
    congrArg (fun k : conjugationMaps X Y ⟶ conjugationMaps X' Y' => k.app n x)
      (conjugation_comp f h (discreteSSet.toPoint g))

/-- The map `Map_{ℤ/2}(X, Y) → Map_{ℤ/2}(X', Y')` that equivariant maps `X' → X` and `Y → Y'`
induce, composition with both. On components it is composition with both maps in the homotopy
category of `ℤ/2`-spectra (`FurtherNotions.TheorySpaces.equivariantClassesEquiv_map`).

See more: standard textbooks -/
def equivariantMaps.map (f : X' ⟶ X) (h : Y ⟶ Y') : equivariantMaps X Y ⟶ equivariantMaps X' Y' :=
  CobordismLurie.equivariantPostcompose _ (conjugationMap f h)

/-- A composite acts on equivariant maps as the composite of the actions. -/
theorem equivariantPostcomp_eq_comp {G P Y Y' Y'' : SSet.{u}} [GrpObj G] [ModObj G P] [ModObj G Y]
    [ModObj G Y'] [ModObj G Y''] {f : Y ⟶ Y'} {g : Y' ⟶ Y''} {k : Y ⟶ Y''} [IsModHom G f]
    [IsModHom G g] [IsModHom G k] (e : k = f ≫ g) : CobordismLow.equivariantPostcomp (G := G) P k =
      CobordismLow.equivariantPostcomp P f ≫ CobordismLow.equivariantPostcomp P g := by
  subst e
  exact (CobordismLow.equivariantPostcomp_comp f g).symm

theorem equivariantMaps.map_comp {X'' Y'' : GSpectrum.{0} ℤˣ} (f : X' ⟶ X) (h : Y ⟶ Y')
    (f' : X'' ⟶ X') (h' : Y' ⟶ Y'') :
    equivariantMaps.map (f' ≫ f) (h ≫ h') = equivariantMaps.map f h ≫ equivariantMaps.map f' h' :=
  equivariantPostcomp_eq_comp (bimap_comp spectrumMapsFunctor f.hom f'.hom h.hom h'.hom)

theorem equivariantMaps.map_id (X Y : GSpectrum.{0} ℤˣ) :
    equivariantMaps.map (𝟙 X) (𝟙 Y) = 𝟙 _ := by
  have h : conjugationMap (𝟙 X) (𝟙 Y) = 𝟙 (conjugationMaps X Y) := bimap_id spectrumMapsFunctor _ _
  ext n a
  refine Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun b => ?_))
  ext p
  exact congrArg (fun k : conjugationMaps X Y ⟶ conjugationMaps X Y => k.app c (a.1.app c b p)) h

/-- Changes of the source and of the target commute. -/
theorem equivariantMaps.map_comm (f : X' ⟶ X) (h : Y ⟶ Y') :
    equivariantMaps.map (𝟙 X) h ≫ equivariantMaps.map f (𝟙 Y') =
      equivariantMaps.map f (𝟙 Y) ≫ equivariantMaps.map (𝟙 X') h := by
  rw [← equivariantMaps.map_comp, ← equivariantMaps.map_comp, Category.comp_id, Category.id_comp,
    Category.comp_id, Category.id_comp]

theorem equivariantMaps.map_comp_id (Y : GSpectrum.{0} ℤˣ) {X X' X'' : GSpectrum.{0} ℤˣ}
    (f : X' ⟶ X) (f' : X'' ⟶ X') : equivariantMaps.map (f' ≫ f) (𝟙 Y) =
      equivariantMaps.map f (𝟙 Y) ≫ equivariantMaps.map f' (𝟙 Y) :=
  (congrArg (equivariantMaps.map _) (Category.comp_id (𝟙 Y)).symm).trans
    (equivariantMaps.map_comp f (𝟙 Y) f' (𝟙 Y))

/-- The `ℤ/2`-spectrum `A^γ ∧ S^{σ-1}`, for the trivial action on `A`. Its homotopy fixed points are
the spectrum `A_H` of Definition 6.41 (iii). -/
abbrev barStarTwist (A : SequentialSpectrum.{0}) : GSpectrum.{0} ℤˣ :=
  GSpectrum.deltaTwist (GSpectrum.gammaTwist ((GSpectrum.trivial ℤˣ).obj A))

/-- The space `I_n(G, ρ)^Hermitian` of Hermitian theories in dimension `n`, for `ρ : G → O(k)`: the
maps from `Σᵏ MTG` to `(Σ^{n+1} Iℤ(1))_H`. A theory gives a closed manifold of dimension `l ≤ k`,
with a `G`-structure on its tangent bundle, a Hermitian super `(n - l)`-line.

By Definition 6.41 (iii) the spectrum `A_H` is that of the homotopy fixed points of `A^γ ∧ S^{σ-1}`.
So a map from `Σᵏ MTG` to it is an equivariant map from `Σᵏ MTG`, with the trivial action, to
`A^γ ∧ S^{σ-1}`.

See more: freed-hopkins-reflection-positivity-invertible-phases p.64
See more: freed-hopkins-reflection-positivity-invertible-phases p.53
Convention: a map to the homotopy fixed points `A_H`, for `A = Σ^{n+1} Iℤ(1)`, is an equivariant map from `Σᵏ MTG`, with the trivial action, to `A^γ ∧ S^{σ-1}`; fixed points are taken after the suspension (the two commute); `Σᵏ MTG` is taken as the loops of its shift; any `n`, `k` and group `G` with a topology. -/
def hermitianTheories (n : ℕ) {k : ℕ} {G : Type} [Group G] [TopologicalSpace G]
    (ρ : G →ₜ* Matrix.orthogonalGroup (Fin k) ℝ) : SSet.{0} :=
  equivariantMaps
    ((GSpectrum.trivial ℤˣ).obj (SequentialSpectrum.madsenTillmannSuspension ρ).shiftOne.loop)
    (barStarTwist (Supplements.dimensionTarget n andersonDual))

end FurtherNotions.TheorySpaces
