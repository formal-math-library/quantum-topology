import Canon.AlgebraicTopology.Spectrum.SModule.Basic
import Canon.AlgebraicTopology.Spectrum.LSpectrum.OperadicSmash

/-!
# Linear isometries and the smash product of S-modules

The restriction of a linear isometry `U ⊕ U → U` to the second summand, and the smash product and
the function spectrum of two S-modules.
-/

universe u v

open CategoryTheory Opposite

noncomputable section

namespace CoordinateFree

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

/-- The inclusion `i₂ : U → U ⊕ U`, `u ↦ (0, u)`, of the second summand. -/
def secondSummandIsometry : U →ₗᵢ[ℝ] PiLp 2 (fun _ : Fin 2 => U) where
  toLinearMap := (WithLp.linearEquiv 2 ℝ (Fin 2 → U)).symm.toLinearMap ∘ₗ
    LinearMap.single ℝ (fun _ : Fin 2 => U) 1
  norm_map' x := PiLp.norm_single 2 (fun _ : Fin 2 => U) 1 x

/-- The restriction `g ∘ i₂ : U → U` of a linear isometry `g : U ⊕ U → U` to the second summand. -/
def LinearIsometrySpace.restrictSecond (g : LinearIsometrySpace (PiLp 2 fun _ : Fin 2 => U) U) :
    LinearIsometrySpace U U :=
  ⟨g.toLinearIsometry.comp secondSummandIsometry⟩

/-- The subspace `0` of `U`. -/
def IndexingSet.zeroLevel : (IndexingSet.univ : IndexingSet U) :=
  ⟨⊥, (inferInstance : FiniteDimensional ℝ (⊥ : Submodule ℝ U))⟩

/-- The image of a subspace `V` under `g ∘ i₂` is the image of `0 ⊕ V` under `g`. -/
theorem IndexingSet.mapIsometry_restrictSecond
    (g : LinearIsometrySpace (PiLp 2 fun _ : Fin 2 => U) U)
    (V : (IndexingSet.univ : IndexingSet U)) :
    (IndexingSet.mapIsometry g.restrictSecond.toLinearIsometry V).1 =
      (IndexingSet.imageLevel g ![IndexingSet.zeroLevel, V]).1 := by
  have key : V.1.map secondSummandIsometry.toLinearMap =
      (IndexingSet.piLevel ![IndexingSet.zeroLevel, V]).1 := by
    apply le_antisymm
    · rintro _ ⟨u, hu, rfl⟩
      refine ⟨fun i => ⟨Pi.single (M := fun _ : Fin 2 => U) 1 u i, ?_⟩, ?_⟩
      · fin_cases i
        · exact (Submodule.mem_bot ℝ).2 rfl
        · simpa using hu
      · rfl
    · rintro _ ⟨y, rfl⟩
      have h0 : ((y 0 : ↥(IndexingSet.zeroLevel (U := U)).1) : U) = 0 :=
        (Submodule.mem_bot ℝ).1 (y 0).2
      refine ⟨(y 1 : U), (y 1).2, ?_⟩
      ext i
      fin_cases i
      · exact h0.symm
      · rfl
  change V.1.map (g.toLinearIsometry.comp secondSummandIsometry).toLinearMap =
    (IndexingSet.piLevel ![IndexingSet.zeroLevel, V]).1.map g.toLinearIsometry.toLinearMap
  rw [← key, ← Submodule.map_comp]
  rfl

section Abstract

variable {𝕄 : Monad (Spectrum.{u, v} (IndexingSet.univ : IndexingSet U))} (L : LSmashStructure 𝕄)

/-- If `M` is an S-module, so is `M ∧ N` for every `N`. -/
theorem LSmashStructure.isSModule_smash {M : 𝕄.Algebra} (hM : L.IsSModule M) (N : 𝕄.Algebra) :
    L.IsSModule ((L.smash.obj M).obj N) := by
  have : IsIso (L.unitMap.app M) := hM
  have e : L.unitMap.app ((L.smash.obj M).obj N) =
      inv (L.assoc L.sphere M N).hom ≫ (L.smash.map (L.unitMap.app M)).app N := by
    rw [← L.unitMap_assoc M N, IsIso.inv_hom_id_assoc]
  show IsIso _
  rw [e]
  infer_instance

/-- The smash product `M ∧_S N` of S-modules, which is their smash product as `𝕄`-algebras. -/
def LSmashStructure.SModule.smash (M N : L.SModule) : L.SModule :=
  ⟨(L.smash.obj M.obj).obj N.obj, L.isSModule_smash M.property N.obj⟩

/-- The function spectrum `F_S(M, N) = S ∧ F(M, N)` of S-modules. -/
def LSmashStructure.SModule.functionSpectrum (M N : L.SModule) : 𝕄.Algebra :=
  (L.smash.obj L.sphere).obj ((L.function.obj (op M.obj)).obj N.obj)

end Abstract

end CoordinateFree
