import Canon.Lemmas.ComplementaryLemmas.SeparateSmash.ModuleMaps
import Canon.Lemmas.CellRounds.FreeModule
import Canon.Lemmas.SphereCells.Cofiber

/-!
# A module with one cell that is not zero

Over every S-algebra `R` the sphere module `S_R^(n+1)` is the cofiber of `S_R^n` in its cone. In the
model of separate continuity, over a discrete monoid with `0 ≠ 1`, it is not an initial module.

## Main results

* `ComplementaryLemmas.SkeletalFiltration.exists_isPushout_sphere`
* `ComplementaryLemmas.SkeletalFiltration.exists_isPushout_isEmpty_isInitial`
-/

universe u

open CategoryTheory Limits CoordinateFree HomotopicalAlgebra OnePoint unitInterval
  FoundationalLemmas.SphereLSpectrum

noncomputable section

namespace ComplementaryLemmas.SkeletalFiltration

/-- The sphere module `S_R^(n+1)` is the cofiber of the sphere module `S_R^n` in its cone. -/
theorem exists_isPushout_sphere {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    {𝕃 : Monad (Spectrum.{u, u} (IndexingSet.univ : IndexingSet U))} {L : LSmashStructure 𝕃}
    (R : L.SAlgebra) {n : ℕ}
    (S : IntSphereSpectrum.{u, u} (IndexingSet.univ : IndexingSet U) (.ofNat (n + 1))) :
    ∃ (a : Σ q : ℤ, Σ T : IntSphereSpectrum.{u, u} (IndexingSet.univ : IndexingSet U) q,
        SmashWithSpace.{u, 0, u} T.spectrum (1 : I)) (X : R.Mod) (_ : IsInitial X)
      (g : L.freeRModule R a.2.1.spectrum ⟶ X) (i : X ⟶ L.freeRModule R S.spectrum)
      (c : L.freeRModule R a.2.2.spectrum ⟶ L.freeRModule R S.spectrum),
      a.1 = n ∧ IsPushout g (L.sphereCell R a) i c := by
  obtain ⟨Z, hZ⟩ := exists_isZero_spectrum (IndexingSet.univ : IndexingSet U)
  obtain ⟨T, _, hT⟩ := exists_isFreeAt (zeroLevel U) (∞ : Sphere n)
  obtain ⟨C, hC⟩ := hT.exists_cone (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n + 1))
    (SuspensionSpectrum.toShiftDesuspension S).isFreeAt hZ
  obtain ⟨c, hc⟩ :=
    hC (Spectrum.basicCell ⟨.ofNat n, hT.shiftDesuspension.toSuspensionSpectrum, C⟩) fun _ => rfl
  have : PreservesColimitsOfSize.{0, 0} (CellRounds.freeFunctor L R) :=
    CellRounds.preservesColimits_freeFunctor R
  exact ⟨⟨.ofNat n, hT.shiftDesuspension.toSuspensionSpectrum, C⟩, _,
    hZ.isInitial.isInitialObj (CellRounds.freeFunctor L R), _, _, _, rfl,
    hc.map (CellRounds.freeFunctor L R)⟩

open SeparateSmash

variable (A : Type) [MonoidWithZero A] [Nontrivial A] [TopologicalSpace A] [DiscreteTopology A]

/-- The free module on a based space with two points is not initial when `0 ≠ 1` in the monoid. -/
theorem isEmpty_isInitial_freeRModule {E : Spectrum.{0, 0} BasedSetModel.univR0}
    {x : E.obj.space BasedSetModel.V0} (hx : x ≠ E.obj.base BasedSetModel.V0) :
    IsEmpty (IsInitial (separateSmash.freeRModule (alg A) E)) := by
  classical
  refine ⟨fun h => hx ?_⟩
  let F := separateSmash.freeRModule (alg A) E
  have e : 𝟙 F = modHom (fun _ => pt F.obj.carrier) continuous_const rfl fun a _ =>
    (actFn_pt F a).symm := h.hom_ext _ _
  let E' : Space := idMonad.free.obj E
  let p : SmPt (monObj A) (smObj sphere E') → car E' :=
    smDesc (fun a y => if a = (0 : A) then pt E' else fn (unitMapApp E') y)
      (fun y => (if_pos rfl).trans (if_pos rfl).symm)
      fun a => (ite_eq_left_iff.2 fun _ => fn_base _).trans (if_pos rfl).symm
  have h1 := congrArg (fun f : F ⟶ F => p (fn f.hom.hom (sm (M := monObj A) (N := smObj sphere E')
    (1 : A) (sm (M := sphere) (N := E') true x)))) e
  exact (if_neg one_ne_zero).symm.trans (h1.trans (if_pos rfl))

/-- **A module with one cell that is not zero**: over a discrete monoid with `0 ≠ 1`, the cofiber of
a sphere module `S_R^0` in its cone. -/
theorem exists_isPushout_isEmpty_isInitial :
    ∃ (a : Σ q : ℤ, Σ T : IntSphereSpectrum.{0, 0} BasedSetModel.univR0 q,
        SmashWithSpace.{0, 0, 0} T.spectrum (1 : I)) (X Y : (alg A).Mod) (_ : IsInitial X)
      (g : separateSmash.freeRModule (alg A) a.2.1.spectrum ⟶ X) (i : X ⟶ Y)
      (c : separateSmash.freeRModule (alg A) a.2.2.spectrum ⟶ Y),
      a.1 = 0 ∧ IsPushout g (separateSmash.sphereCell (alg A) a) i c ∧ IsEmpty (IsInitial Y) := by
  obtain ⟨E, ε, hE⟩ := exists_isFreeAt (zeroLevel BasedSetModel.R0) (∞ : Sphere 1)
  obtain ⟨a, X, hX, g, i, c, ha, hc⟩ :=
    exists_isPushout_sphere (alg A) (n := 0) hE.shiftDesuspension.toSuspensionSpectrum
  refine ⟨a, X, _, hX, g, i, c, ha, hc,
    isEmpty_isInitial_freeRModule A (x := ε.1 (OnePoint.some 0)) fun h => ?_⟩
  obtain ⟨f, hf⟩ := hE.exists_hom (Y := (spc (Sphere 1) ∞).A) ⟨.id _, rfl⟩
  exact coe_ne_infty _ ((hf (OnePoint.some 0)).symm.trans ((congrArg _ h).trans (f.hom.map_base _)))

end ComplementaryLemmas.SkeletalFiltration
