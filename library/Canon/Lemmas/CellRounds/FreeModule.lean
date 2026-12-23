import Canon.AlgebraicTopology.Spectrum.CellularChains
import Canon.AlgebraicTopology.Spectrum.SModule.CellModule
import Canon.Lemmas.CategoryTheory.CellComplexClass
import Canon.Lemmas.CellRounds.Coproducts

/-!
# Free modules on cell spectra

For an S-algebra `R` the free `R`-module functor preserves colimits, and it sends the basic cells of
spectra to the cells of `R`-modules. So the free `R`-module on a cell spectrum is a cell
`R`-module.

* `CellRounds.freeFunctor`: the free `R`-module functor on spectra.
* `CellRounds.isCellRModule_freeRModule`: it sends cell spectra to cell `R`-modules.
-/

universe u v w w'

open CategoryTheory Limits HomotopicalAlgebra CoordinateFree

noncomputable section

namespace CellRounds

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  {𝕃 : Monad (Spectrum.{u, v} (IndexingSet.univ : IndexingSet U))} (L : LSmashStructure 𝕃)

/-- Exchanging the factors is natural in the second one. -/
def flipIso (M : 𝕃.Algebra) : L.smash.flip.obj M ≅ L.smash.obj M :=
  NatIso.ofComponents (fun N => (L.braid M N).symm) fun {N N'} f => by
    change (L.smash.map f).app M ≫ (L.braid M N').inv = (L.braid M N).inv ≫ (L.smash.obj M).map f
    rw [Iso.comp_inv_eq, Category.assoc, L.braid_naturality_right M f, Iso.inv_hom_id_assoc]

/-- The smash product with a fixed first factor preserves colimits. -/
theorem preservesColimits_smash (M : 𝕃.Algebra) :
    PreservesColimitsOfSize.{w, w'} (L.smash.obj M) := by
  have := (L.adj M).leftAdjoint_preservesColimits
  exact preservesColimits_of_natIso (flipIso L M)

variable {L} (R : L.SAlgebra)

/-- The underlying `𝕃`-spectrum of an `R`-module. -/
def underlying : R.Mod ⥤ 𝕃.Algebra where
  obj M := M.obj.carrier
  map f := f.hom.hom

/-- A map out of an `R`-module is linear along a map of `R`-modules after which it is linear. -/
theorem linear_of_comp {M N P : R.Mod} (i : M ⟶ N) (t : M ⟶ P) (d : N.obj.carrier ⟶ P.obj.carrier)
    (h : i.hom.hom ≫ d = t.hom.hom) :
    (L.smash.obj R.carrier.obj).map i.hom.hom ≫ (L.smash.obj R.carrier.obj).map d ≫ P.obj.act =
      (L.smash.obj R.carrier.obj).map i.hom.hom ≫ N.obj.act ≫ d := by
  have e1 : (L.smash.obj R.carrier.obj).map i.hom.hom ≫ N.obj.act = M.obj.act ≫ i.hom.hom :=
    i.hom.comm
  have e2 : (L.smash.obj R.carrier.obj).map t.hom.hom ≫ P.obj.act = M.obj.act ≫ t.hom.hom :=
    t.hom.comm
  rw [← Functor.map_comp_assoc, h, e2, reassoc_of% e1, h]

/-- A cocone of `R`-modules is a colimit once its underlying `𝕃`-spectra form one. -/
def isColimitOfUnderlying {J : Type w} [Category.{w'} J] {K : J ⥤ R.Mod} {c : Cocone K}
    (hc : IsColimit ((underlying R).mapCocone c)) : IsColimit c where
  desc s := ObjectProperty.homMk ⟨hc.desc ((underlying R).mapCocone s), by
    have : PreservesColimitsOfSize.{w', w} (L.smash.obj R.carrier.obj) :=
      preservesColimits_smash L R.carrier.obj
    exact (isColimitOfPreserves (L.smash.obj R.carrier.obj) hc).hom_ext fun j =>
      linear_of_comp R (c.ι.app j) (s.ι.app j) _ (hc.fac ((underlying R).mapCocone s) j)⟩
  fac s j := ObjectProperty.hom_ext _ (LSmashStructure.ModuleSpectrum.Hom.ext (hc.fac _ j))
  uniq s m hm := ObjectProperty.hom_ext _ (LSmashStructure.ModuleSpectrum.Hom.ext
    (hc.uniq ((underlying R).mapCocone s) m.hom.hom fun j =>
      congrArg (fun f => f.hom.hom) (hm j)))

variable (L) in
/-- The free `R`-module functor `X ↦ R ∧ (S ∧ 𝕃X)` on spectra. -/
def freeFunctor : Spectrum.{u, v} (IndexingSet.univ : IndexingSet U) ⥤ R.Mod where
  obj := L.freeRModule R
  map := L.freeRModuleMap R
  map_id X := ObjectProperty.hom_ext _ (LSmashStructure.ModuleSpectrum.Hom.ext (by
    change (L.smash.obj R.carrier.obj).map ((L.smash.obj L.sphere).map (𝕃.free.map (𝟙 X))) = 𝟙 _
    rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
      CategoryTheory.Functor.map_id]))
  map_comp f g := ObjectProperty.hom_ext _ (LSmashStructure.ModuleSpectrum.Hom.ext (by
    change (L.smash.obj R.carrier.obj).map ((L.smash.obj L.sphere).map (𝕃.free.map (f ≫ g))) =
      (L.smash.obj R.carrier.obj).map ((L.smash.obj L.sphere).map (𝕃.free.map f)) ≫
        (L.smash.obj R.carrier.obj).map ((L.smash.obj L.sphere).map (𝕃.free.map g))
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
      CategoryTheory.Functor.map_comp]))

/-- The free `R`-module functor preserves colimits. -/
theorem preservesColimits_freeFunctor :
    PreservesColimitsOfSize.{w', w} (freeFunctor L R) where
  preservesColimitsOfShape {J _} := ⟨fun {K} => ⟨fun {c} hc => ⟨isColimitOfUnderlying R (by
    have := 𝕃.adj.leftAdjoint_preservesColimits
    have : PreservesColimitsOfSize.{w', w} (L.smash.obj L.sphere) :=
      preservesColimits_smash L L.sphere
    have : PreservesColimitsOfSize.{w', w} (L.smash.obj R.carrier.obj) :=
      preservesColimits_smash L R.carrier.obj
    exact isColimitOfPreserves
      (𝕃.free ⋙ L.smash.obj L.sphere ⋙ L.smash.obj R.carrier.obj) hc)⟩⟩⟩

/-- The free `R`-module functor sends the basic cells of spectra to the cells of `R`-modules. -/
theorem freeFunctor_map_basicCell (a : Σ q : ℤ,
    Σ S : IntSphereSpectrum.{u, v} (IndexingSet.univ : IndexingSet U) q,
      SmashWithSpace.{u, 0, v} S.spectrum (1 : unitInterval)) :
    (freeFunctor L R).map (Spectrum.basicCell a) = L.sphereCell R a := rfl

/-- **The free `R`-module on a cell spectrum is a cell `R`-module.** -/
theorem isCellRModule_freeRModule {Z E : Spectrum.{u, v} (IndexingSet.univ : IndexingSet U)}
    (hZ : IsZero Z) (h : Spectrum.IsCellAttachment (hZ.to_ E)) :
    R.IsCellRModule (L.freeRModule R E) := by
  obtain ⟨c⟩ := h
  have h₀ : PreservesColimitsOfSize.{0, 0} (freeFunctor L R) := preservesColimits_freeFunctor R
  have hv : PreservesColimitsOfSize.{v, v} (freeFunctor L R) := preservesColimits_freeFunctor R
  have hℕ : PreservesWellOrderContinuousOfShape ℕ (freeFunctor L R) := ⟨fun _ _ => inferInstance⟩
  have hI : IsInitial ((freeFunctor L R).obj Z) := hZ.isInitial.isInitialObj _
  refine ⟨_, hI, ⟨?_⟩⟩
  have e : hI.to (L.freeRModule R E) = (freeFunctor L R).map (hZ.to_ E) := hI.hom_ext _ _
  rw [e]
  exact
    { toTransfiniteCompositionOfShape := c.toTransfiniteCompositionOfShape.map (freeFunctor L R)
      attachCells := fun n hn =>
        show AttachCells.{v} (fun a => (freeFunctor L R).map (Spectrum.basicCell a))
            ((freeFunctor L R).map (c.F.map (homOfLE (Order.le_succ n)))) from
          (c.attachCells n hn).map _ (freeFunctor L R) }

end CellRounds
