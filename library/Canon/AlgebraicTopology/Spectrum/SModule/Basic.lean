import Canon.AlgebraicTopology.Spectrum.LSpectrum.Basic
import Canon.AlgebraicTopology.Spectrum.LSpectrum.OperadicSmash
import Mathlib.CategoryTheory.Localization.Construction
import Mathlib.CategoryTheory.Quotient

/-!
# S-modules

For a monad on spectra with a smash product on its algebras, the S-modules are the algebras whose
unit map is an isomorphism.  The file defines their category, the free S-modules and those of the
spheres, homotopies and homotopy fibres, the homotopy category and its localisation at the weak
equivalences.
-/

universe u v

open CategoryTheory Limits Module

noncomputable section

namespace CoordinateFree

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

set_option hygiene false in
local notation "𝕌" => (IndexingSet.univ : IndexingSet U)

variable {𝕃 : Monad (Spectrum.{u, v} 𝕌)} (L : LSmashStructure 𝕃)

/-- An `𝕃`-spectrum is an *S-module* when its unit map `λ : S ∧_𝕃 M → M` is an isomorphism. A
coequaliser of two maps between S-modules is an S-module, by theorem
`CoordinateFree.LSmashStructure.isSModule_of_isColimit_cofork`.

Convention: wider than the usual definition, `𝕃` is any monad on spectra and `L` any smash structure with sphere and unit map on its algebras; the linear isometries monad with the operadic smash product is the case `LinearIsometriesMonad.SModuleStructure.IsSModule`.

See more: standard textbooks
Original citation: Elmendorf, Kriz, Mandell, May (1997), Rings, modules, and algebras in stable homotopy theory, p.44.
See more: Elmendorf–Kriz–Mandell–May, Modern foundations for stable homotopy theory, Definition 5.1;
Mandell–May, Equivariant orthogonal spectra and S-modules -/
def LSmashStructure.IsSModule : ObjectProperty 𝕃.Algebra := fun M => IsIso (L.unitMap.app M)

/-- The category of S-modules: the full subcategory of `𝕃`-spectra on those whose unit map
`S ∧_𝕃 M → M` is an isomorphism.

Convention: as for `LSmashStructure.IsSModule`, `L` is any smash structure on the algebras of a monad on spectra, the usual case being the linear isometries monad.

See more: standard textbooks
Original citation: Elmendorf, Kriz, Mandell, May (1997), Rings, modules, and algebras in stable homotopy theory, p.44.
See more: Elmendorf–Kriz–Mandell–May, Modern foundations for stable homotopy theory, Definition 5.1;
Mandell–May, Equivariant orthogonal spectra and S-modules -/
abbrev LSmashStructure.SModule := L.IsSModule.FullSubcategory

/-- The smash product of the sphere with the free algebra on the spectrum `X`. -/
def LSmashStructure.freeSModule (X : Spectrum.{u, v} 𝕌) : 𝕃.Algebra :=
  (L.smash.obj L.sphere).obj (𝕃.free.obj X)

/-- The object `freeSModule` for the suspension spectrum `E` of the sphere of dimension `q`. -/
def LSmashStructure.sphereSModule (q : ℕ)
    (E : SuspensionSpectrum.{u, 0, v} 𝕌 (OnePoint.infty : OnePoint (EuclideanSpace ℝ (Fin q)))) :
    𝕃.Algebra :=
  L.freeSModule E.spectrum

/-- The object `freeSModule` for the sphere spectrum `E` that is desuspended by `V`. -/
def LSmashStructure.negSphereSModule (V : 𝕌) (E : SphereSpectrum.{u, v} V) : 𝕃.Algebra :=
  L.freeSModule E.spectrum

/-- The map of prespectra that belongs to the point `t` in the family `h` of maps. -/
def TensorHom.slice {A : IndexingSet U} {K : Type*} [TopologicalSpace K]
    {X Y : Prespectrum.{u, v} A} (h : TensorHom K X Y) (t : K) : X ⟶ Y :=
  ⟨fun V => (h.map V).curry t, fun V => h.map_base V t,
    fun V W hVW p => h.map_structureMap V W hVW t p⟩

/-- A homotopy between maps `f` and `g` of S-modules `M → N`: a continuous family, indexed by the
unit interval, of maps of the underlying prespectra, each of which commutes with the structure
maps of the `𝕃`-spectra, starting at `f` and ending at `g`.

Convention: a map `M ∧ I₊ → N` is given in adjoint form, as a family of maps `M → N` continuous in the parameter; `L` is any smash structure on the algebras of a monad on spectra.

See more: standard textbooks
Original citation: Elmendorf, Kriz, Mandell, May (1997), Rings, modules, and algebras in stable homotopy theory, p.46.
See more: Elmendorf, Kriz, Mandell, May, Modern foundations for stable homotopy theory, §5, after
Theorem 5.5; Rezk, Notes on the Hopkins–Miller theorem, Proposition 8.4; Mandell–May, Equivariant
orthogonal spectra and S-modules -/
structure LSmashStructure.SModule.Homotopy {M N : L.SModule} (f g : M ⟶ N) where
  /-- The family of maps of prespectra, indexed by the unit interval. -/
  toTensorHom : TensorHom unitInterval M.obj.A.obj N.obj.A.obj
  slice_comm : ∀ t, (𝕃 : Spectrum.{u, v} 𝕌 ⥤ Spectrum.{u, v} 𝕌).map
      (ObjectProperty.homMk (toTensorHom.slice t) : M.obj.A ⟶ N.obj.A) ≫ N.obj.a =
    M.obj.a ≫ (ObjectProperty.homMk (toTensorHom.slice t) : M.obj.A ⟶ N.obj.A)
  slice_zero : toTensorHom.slice 0 = f.hom.f.hom
  slice_one : toTensorHom.slice 1 = g.hom.f.hom

/-- The maps of S-modules that are weak equivalences of the underlying spectra. -/
def LSmashStructure.SModule.weakEquivalences : MorphismProperty L.SModule :=
  fun _ _ f => Spectrum.IsWeakEquivalence f.hom.f

/-- An algebra whose spaces are the spaces of paths in those of `N` that start at the base point,
and whose evaluation maps are maps of algebras. -/
structure PathLSpectrum (N : 𝕃.Algebra) where
  /-- The algebra of paths. -/
  carrier : 𝕃.Algebra
  /-- The homeomorphisms of its spaces with the spaces of paths. -/
  pathEquiv : ∀ V, carrier.A.obj.space V ≃ₜ
    {ω : C(unitInterval, N.A.obj.space V) // ω 0 = N.A.obj.base V}
  pathEquiv_base : ∀ V t, (pathEquiv V (carrier.A.obj.base V)).1 t = N.A.obj.base V
  pathEquiv_structureMap : ∀ V W h p t,
    (pathEquiv W (carrier.A.obj.structureMap V W h p)).1 t =
      N.A.obj.structureMap V W h ((pathEquiv V p.1).1 t, p.2)
  /-- The evaluation of paths at a time. -/
  eval : unitInterval → (carrier ⟶ N)
  eval_apply : ∀ t V x, (eval t).f.hom.map V x = (pathEquiv V x).1 t

/-- The map that sends a path to its end. -/
abbrev PathLSpectrum.endpoint {N : 𝕃.Algebra} (P : PathLSpectrum N) : P.carrier ⟶ N :=
  P.eval 1

/-- The homotopy fibre of `f`: the pullback of `f` and the map that sends a path to its end. -/
def PathLSpectrum.fiber [HasPullbacks 𝕃.Algebra] {M N : 𝕃.Algebra} (f : M ⟶ N)
    (P : PathLSpectrum N) : 𝕃.Algebra :=
  pullback f P.endpoint

/-- The smash product of the sphere with the algebra of paths in `N`. -/
def LSmashStructure.pathSModule {N : 𝕃.Algebra} (P : PathLSpectrum N) : 𝕃.Algebra :=
  (L.smash.obj L.sphere).obj P.carrier

/-- The smash product of the sphere with the homotopy fibre of a map of S-modules. -/
def LSmashStructure.fiberSModule [HasPullbacks 𝕃.Algebra] {M N : L.SModule} (f : M ⟶ N)
    (P : PathLSpectrum N.obj) : 𝕃.Algebra :=
  (L.smash.obj L.sphere).obj (P.fiber f.hom)

/-- Two maps of S-modules are related when there is a homotopy from the first to the second. -/
def LSmashStructure.SModule.homotopyRel : HomRel L.SModule :=
  fun _ _ f g => Nonempty (SModule.Homotopy L f g)

/-- The category of S-modules in which homotopic maps are identified. -/
abbrev LSmashStructure.SModule.HomotopyCategory :=
  CategoryTheory.Quotient (SModule.homotopyRel L)

/-- The localisation of the homotopy category of S-modules at the weak equivalences. -/
abbrev LSmashStructure.SModule.DerivedCategory :=
  ((SModule.weakEquivalences L).map (Quotient.functor (SModule.homotopyRel L))).Localization

variable {A : IndexingSet U}

/-- The homotopy group of degree `-n` of the spectrum, read at the level `V`. -/
def Spectrum.upperHomotopyGroup (E : Spectrum.{u, v} A) (n : ℤ) (V : A)
    (h : 0 ≤ -n + finrank ℝ V.1) : Type v :=
  E.homotopyGroup (-n) V h

/-- The homotopy groups of positive degree are trivial. -/
def Spectrum.IsCoconnective (E : Spectrum.{u, v} A) : Prop :=
  ∀ q : ℤ, 0 < q → ∀ (V : A) (h : 0 ≤ q + finrank ℝ V.1), Subsingleton (E.homotopyGroup q V h)

end CoordinateFree
