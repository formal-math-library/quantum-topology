import Canon.ClassicalLanglands.ConstantScalars
import Canon.Lemmas.ClassicalLanglands.CurveBridge.Lattices
import Canon.Lemmas.ClassicalLanglands.FlasqueModules
import Canon.Lemmas.ClassicalLanglands.Hypercohomology.Flasque

/-!
# Maps linear over the constants at the generic point

A map of modules on an integral scheme that is linear over the constants alone, such as a
connection, still acts on the generic fibre, linearly over the constants, and carries stalks into
stalks.  A short exact sequence of modules stays exact over the constants.

## Main definitions

* `CurveBridge.constantsFibreMap`: the map of generic fibres.

## Main results

* `AlgebraicGeometry.Scheme.Modules.shortExact_map_toConstantScalars`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite AlgebraicSet

noncomputable section

namespace AlgebraicGeometry.Scheme.Modules

variable {R : CommRingCat.{u}} {Y : Scheme.{u}} (g : Y ⟶ Spec R)

/-- The scalars act on the sections over an open through their restriction. -/
theorem toConstantScalars_smul (F : Y.Modules) (U : Y.Opens) (r : R) (s : Γ(F, U)) :
    (r • (show ((toConstantScalars g).obj F).obj.obj (op U) from s) :
        ((toConstantScalars g).obj F).obj.obj (op U)) =
      (show ((toConstantScalars g).obj F).obj.obj (op U) from
        (Y.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op (globalScalars g r) • s : Γ(F, U))) :=
  rfl

instance preservesFiniteLimits_toConstantScalars :
    PreservesFiniteLimits (toConstantScalars g) := by
  have h₁ : PreservesFiniteLimits
      (toConstantScalars g ⋙ ClassicalLanglands.toAbelianSheaf R Y.toTopCat) :=
    inferInstanceAs (PreservesFiniteLimits (toAbSheaf (X := Y)))
  have : (ClassicalLanglands.toAbelianSheaf R Y.toTopCat ⋙
      sheafToPresheaf (Opens.grothendieckTopology Y.toTopCat) Ab.{u}).ReflectsIsomorphisms :=
    inferInstanceAs (sheafToPresheaf (Opens.grothendieckTopology Y.toTopCat) (ModuleCat.{u} R) ⋙
      (Functor.whiskeringRight _ _ _).obj
        (forget₂ (ModuleCat.{u} R) Ab.{u})).ReflectsIsomorphisms
  have := reflectsIsomorphisms_of_comp (ClassicalLanglands.toAbelianSheaf R Y.toTopCat)
    (sheafToPresheaf (Opens.grothendieckTopology Y.toTopCat) Ab.{u})
  have h₂ : ReflectsFiniteLimits (ClassicalLanglands.toAbelianSheaf R Y.toTopCat) :=
    { reflects := fun J _ _ => reflectsLimitsOfShape_of_reflectsIsomorphisms }
  exact @preservesFiniteLimits_of_reflects_of_preserves _ _ _ _ _ _ (toConstantScalars g)
    (ClassicalLanglands.toAbelianSheaf R Y.toTopCat) h₁ h₂

/-- **Short exact sequences of modules stay exact over the constants.** -/
theorem shortExact_map_toConstantScalars {S : ShortComplex Y.Modules} (hS : S.ShortExact) :
    (S.map (toConstantScalars g)).ShortExact := by
  have := hS.mono_f
  exact
    { exact := hS.exact.map_of_mono_of_preservesKernel _ inferInstance inferInstance
      mono_f := inferInstanceAs (Mono ((toConstantScalars g).map S.f))
      epi_g := by
        rw [← TopCat.Sheaf.isLocallySurjective_iff_epi]
        have h := (TopCat.Sheaf.isLocallySurjective_iff_epi ((toAbSheaf (X := Y)).map S.g)).2
          (shortExact_map_toAbSheaf hS).epi_g
        rw [TopCat.Presheaf.isLocallySurjective_iff] at h ⊢
        exact h }

/-- A flasque module is flasque over the constants. -/
theorem isFlasque_toConstantScalars {F : Y.Modules} (hF : F.IsFlasque) :
    TopCat.Sheaf.IsFlasque ((toConstantScalars g).obj F) :=
  ⟨fun i => (ModuleCat.epi_iff_surjective _).2 fun s => hF i.unop.le s⟩

end AlgebraicGeometry.Scheme.Modules

namespace ClassicalLanglands.CurveBridge

open Scheme.Modules (toConstantScalars)

variable {k : Type u} [Field k] {X : Scheme.{u}} [AlgebraicGeometry.IsIntegral X]
  {f : X ⟶ Spec (.of k)} {E M : X.Modules}
  (D : (toConstantScalars f).obj E ⟶ (toConstantScalars f).obj M)

/-- The underlying map of presheaves of groups. -/
def constantsPresheafMap : E.presheaf ⟶ M.presheaf where
  app U := AddCommGrpCat.ofHom
    { toFun := fun s => (D.hom.app U).hom s
      map_zero' := map_zero (D.hom.app U).hom
      map_add' := fun s t => map_add (D.hom.app U).hom s t }
  naturality U V i := by
    ext s
    exact ConcreteCategory.congr_hom (D.hom.naturality i) s

/-- The map of generic fibres, as a map of groups. -/
def constantsFibreMapAux : GenericFibre E →+ GenericFibre M :=
  ((TopCat.Presheaf.stalkFunctor Ab.{u} (genericPoint X)).map (constantsPresheafMap D)).hom

/-- It sends the vector of a section to that of its image. -/
theorem constantsFibreMapAux_toFibre (U : X.Opens) [Nonempty U] (s : Γ(E, U)) :
    constantsFibreMapAux D (toFibre E U s) =
      toFibre M U ((constantsPresheafMap D).app (op U) s) :=
  TopCat.Presheaf.stalkFunctor_map_germ_apply U (genericPoint X) (genericPoint_mem U)
    (constantsPresheafMap D) s

omit [AlgebraicGeometry.IsIntegral X] in
/-- The map on sections commutes with the constants. -/
theorem constantsPresheafMap_smul (U : X.Opens) (c : k) (s : Γ(E, U)) :
    (constantsPresheafMap D).app (op U)
        ((X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op (Scheme.Modules.globalScalars f c) • s :
          Γ(E, U))) =
      (X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op (Scheme.Modules.globalScalars f c) •
        (constantsPresheafMap D).app (op U) s : Γ(M, U)) :=
  map_smul (D.hom.app (op U)).hom c (show ((toConstantScalars f).obj E).obj.obj (op U) from s)

/-- A constant on an open, in the function field. -/
theorem germToFunctionField_globalScalars (f : X ⟶ Spec (.of k)) (U : X.Opens)
    [Nonempty U] (c : k) :
    letI := functionFieldAlgebra f
    X.germToFunctionField U (X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op
      (Scheme.Modules.globalScalars f c)) = algebraMap k X.functionField c := by
  let _ := functionFieldAlgebra f
  rw [← germToFunctionField_constants f U c]
  congr 1

/-- **The map of generic fibres of a map linear over the constants.** -/
def constantsFibreMap :
    letI := functionFieldAlgebra f
    letI := fibreModule f E
    letI := fibreModule f M
    GenericFibre E →ₗ[k] GenericFibre M :=
  letI := functionFieldAlgebra f
  letI := fibreModule f E
  letI := fibreModule f M
  { toFun := constantsFibreMapAux D
    map_add' := map_add _
    map_smul' := fun c v => by
      obtain ⟨U, hU, s, rfl⟩ := exists_toFibre_eq_of_fibre v
      have : Nonempty U := ⟨⟨_, hU⟩⟩
      change constantsFibreMapAux D (algebraMap k X.functionField c • toFibre E U s) =
        algebraMap k X.functionField c • constantsFibreMapAux D (toFibre E U s)
      rw [← germToFunctionField_globalScalars f U c, ← toFibre_smul,
        constantsFibreMapAux_toFibre, constantsPresheafMap_smul, toFibre_smul,
        constantsFibreMapAux_toFibre] }

/-- The map of generic fibres carries stalks into stalks. -/
theorem constantsFibreMap_mem_stalkSubgroup {x : X} {v : GenericFibre E}
    (hv : v ∈ stalkSubgroup E x) :
    constantsFibreMapAux D v ∈ stalkSubgroup M x := by
  obtain ⟨U, hx, s, rfl⟩ := mem_stalkSubgroup.mp hv
  have : Nonempty U := ⟨⟨_, hx⟩⟩
  exact (constantsFibreMapAux_toFibre D U s).symm ▸ toFibre_mem_stalkSubgroup _ hx

/-- The map of generic fibres carries lattices into lattices. -/
theorem constantsFibreMap_mem_lattice [IsAlgClosed k] [IsSmoothProjectiveCurve f] :
    letI := functionFieldAlgebra f
    letI := fibreModule f E
    letI := fibreModule f M
    ∀ P, ∀ v ∈ lattice f E P, constantsFibreMap D v ∈ lattice f M P :=
  fun _ _ hv => constantsFibreMap_mem_stalkSubgroup D hv

end ClassicalLanglands.CurveBridge

end
