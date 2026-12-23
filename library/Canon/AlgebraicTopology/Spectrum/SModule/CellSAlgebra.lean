import Canon.AlgebraicTopology.Spectrum.SModule.CellModule

/-!
# Cell S-algebras

The free S-algebra on an S-module `M` is the one to which every map of S-modules from `M` to an
S-algebra extends uniquely. The sphere S-modules are `S_S^q = S ∧ 𝕃S^q`, `q ∈ ℤ`, and their cones
are `CS_S^q = S ∧ 𝕃CS^q`. A cell S-algebra is built from the initial S-algebra in countably many
rounds, each attaching free S-algebras on cones `CS_S^q` along maps out of those on the spheres
`S_S^q`.

## Main definitions

* `CoordinateFree.LSmashStructure.SAlgebra.Hom`: maps of S-algebras, with their category.
* `CoordinateFree.LSmashStructure.SAlgebra.IsFree`: free S-algebras on S-modules.
* `CoordinateFree.LSmashStructure.SAlgebra.IsCellSAlgebra`: cell S-algebras.
-/

universe u v

open CategoryTheory Limits HomotopicalAlgebra unitInterval

noncomputable section

namespace CoordinateFree.LSmashStructure.SAlgebra

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  {𝕃 : Monad (Spectrum.{u, v} (IndexingSet.univ : IndexingSet U))} {L : LSmashStructure 𝕃}

/-- A map of S-algebras: a map of the underlying `𝕃`-spectra that respects units and products. -/
@[ext]
structure Hom (A B : L.SAlgebra) where
  /-- The map of the underlying `𝕃`-spectra. -/
  hom : A.carrier.obj ⟶ B.carrier.obj
  unit_hom : A.unit ≫ hom = B.unit
  mul_hom : A.mul ≫ hom =
    (L.smash.map hom).app _ ≫ (L.smash.obj B.carrier.obj).map hom ≫ B.mul

/-- The category of S-algebras. -/
instance : Category L.SAlgebra where
  Hom := Hom
  id A := ⟨𝟙 _, Category.comp_id _, by simp⟩
  comp f g := ⟨f.hom ≫ g.hom, by rw [← Category.assoc, f.unit_hom, g.unit_hom], by
    rw [← Category.assoc, f.mul_hom]
    simp only [Category.assoc, g.mul_hom, Functor.map_comp, NatTrans.comp_app,
      NatTrans.naturality_assoc]⟩
  id_comp f := Hom.ext (Category.id_comp _)
  comp_id f := Hom.ext (Category.comp_id _)
  assoc f g h := Hom.ext (Category.assoc _ _ _)

/-- `F` is the *free S-algebra* on `M`, along `ι : M → F`: every map from `M` to an S-algebra
extends to a unique map of S-algebras from `F`. -/
def IsFree {M : 𝕃.Algebra} (F : L.SAlgebra) (ι : M ⟶ F.carrier.obj) : Prop :=
  ∀ (A : L.SAlgebra) (g : M ⟶ A.carrier.obj), ∃! f : F ⟶ A, ι ≫ f.hom = g

variable (L) in
/-- The data of a cell of S-algebras: a sphere spectrum `S^q`, `q ∈ ℤ`, its cone `CS^q`, and the
free S-algebras on the sphere S-module `S_S^q` and on its cone `CS_S^q`. -/
structure Cell where
  /-- The dimension `q`. -/
  dim : ℤ
  /-- The sphere spectrum `S^q`. -/
  sphere : IntSphereSpectrum.{u, v} (IndexingSet.univ : IndexingSet U) dim
  /-- The cone `CS^q = S^q ∧ I`. -/
  cone : SmashWithSpace.{u, 0, v} sphere.spectrum (1 : I)
  /-- The free S-algebra on `S_S^q`. -/
  source : L.SAlgebra
  /-- The map `S_S^q → source`. -/
  sourceι : L.freeSModule sphere.spectrum ⟶ source.carrier.obj
  isFree_source : source.IsFree sourceι
  /-- The free S-algebra on `CS_S^q`. -/
  target : L.SAlgebra
  /-- The map `CS_S^q → target`. -/
  targetι : L.freeSModule cone.spectrum ⟶ target.carrier.obj
  isFree_target : target.IsFree targetι

/-- The inclusion `S_S^q → CS_S^q` of the sphere S-module in its cone. -/
def Cell.inclusion (c : Cell L) :
    L.freeSModule c.sphere.spectrum ⟶ L.freeSModule c.cone.spectrum :=
  (L.smash.obj L.sphere).map (𝕃.free.map c.cone.coneInclusion)

/-- The map of free S-algebras that extends the inclusion `S_S^q → CS_S^q`. -/
def Cell.map (c : Cell L) : c.source ⟶ c.target :=
  (c.isFree_source c.target (c.inclusion ≫ c.targetι)).choose

/-- The map of free S-algebras extends the inclusion of the sphere in its cone. -/
@[reassoc]
theorem Cell.sourceι_map (c : Cell L) :
    c.sourceι ≫ c.map.hom = c.inclusion ≫ c.targetι :=
  (c.isFree_source c.target _).choose_spec.1

/-- `R` is a *cell S-algebra*: it is the colimit of a sequence from an initial S-algebra, each step
of which attaches free S-algebras on cones `CS_S^q` along maps out of the free S-algebras on the
spheres `S_S^q`.

Original citation: Elmendorf, Kriz, Mandell, May (1997), Rings, modules, and algebras in stable homotopy theory, p.156.
See more: Mandell, Operads and operadic algebras in homotopy theory, arXiv:1912.13047, §8, after Example
Theorem 8.1 -/
def IsCellSAlgebra : ObjectProperty L.SAlgebra := fun R =>
  ∃ (X : L.SAlgebra) (hX : IsInitial X),
    Nonempty (RelativeCellComplex.{v} (fun _ : ℕ => Cell.map (L := L)) (hX.to R))

end CoordinateFree.LSmashStructure.SAlgebra
