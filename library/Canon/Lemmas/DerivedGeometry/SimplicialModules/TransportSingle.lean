import Canon.Lemmas.Algebra.SimplicialModules.BaseChange
import Canon.Lemmas.DerivedGeometry.SimplicialModules.LevelSemifree
import Canon.Lemmas.DerivedGeometry.SimplicialModules.LiftBasisSmall
import Canon.Lemmas.DerivedGeometry.SimplicialModules.PositionFibres
import Canon.Lemmas.DerivedGeometry.SimplicialModules.Vertical

/-!
# Transport of total quasi-isomorphisms to positions with at most one preimage

Let a square of tuples have lifts at every level as horizontal maps and bijective maps of rings
as vertical ones.  At a position without preimages the transported map is bijective at every
level; at a position with one preimage it is a base change of the map at the preimage, so it is
bijective on total homology when that is.

## Main results

* `DerivedGeometry.SimplicialModuleTuple.isHomologyEquiv_of_fibre_empty`.
* `DerivedGeometry.SimplicialModuleTuple.isHomologyEquiv_of_fibre_singleton`.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory InfinityCat DerivedGeometry.Koszul
  SimplicialDifferential TensorProduct

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- A composite has one preimage over a position with one preimage at each step. -/
theorem ModuleTuple.fibre_comp_eq_singleton {n m l : FinPtd.{u}} (f : n ⟶ m) (g : m ⟶ l)
    {a : Fin n.card} {i : Fin m.card} {c : Fin l.card} (hf : fibre f i = {a})
    (hg : fibre g c = {i}) : fibre (f ≫ g) c = {a} := by
  ext b
  rw [mem_fibre, Finset.mem_singleton]
  change (f b).bind g = some c ↔ _
  rw [Option.bind_eq_some_iff]
  refine ⟨fun ⟨i', hi', hc⟩ => ?_, fun hb => ?_⟩
  · obtain rfl : i' = i := Finset.mem_singleton.1 (hg ▸ mem_fibre.2 hc)
    exact Finset.mem_singleton.1 (hf ▸ mem_fibre.2 hi')
  · subst hb
    exact ⟨i, mem_fibre.1 (hf.symm ▸ Finset.mem_singleton_self b),
      mem_fibre.1 (hg.symm ▸ Finset.mem_singleton_self i)⟩

namespace SimplicialModuleTuple

/-- The map of rings of a composite. -/
theorem ringMap_comp {X Y Z : SimplicialModuleTuple k} (h : X ⟶ Y) (h' : Y ⟶ Z) :
    ringMap (h ≫ h') = ringMap h ≫ ringMap h' := by
  simp only [ringMap, Functor.map_comp, Functor.whiskerRight_comp]

variable {X X' Y Y' : SimplicialModuleTuple k} {φ : X ⟶ X'} {φ' : Y ⟶ Y'} {w : X ⟶ Y}
  {w' : X' ⟶ Y'} (hφ : ∀ n, ModuleTuple.IsLevelLift (φ.hom.app n))
  (hφ' : ∀ n, ModuleTuple.IsLevelLift (φ'.hom.app n)) (hcomm : φ ≫ w' = w ≫ φ')
  (hwr : ∀ n, Function.Bijective ((ringMap w).app n))
  (hw'r : ∀ n, Function.Bijective ((ringMap w').app n))
  {j : Fin (X'.obj.obj (op ⦋0⦌)).index.card} {j' : Fin (Y'.obj.obj (op ⦋0⦌)).index.card}
  (hj : fibre (w'.hom.app (op ⦋0⦌)).indexHom j' = {j})
include hφ hφ' hcomm hw'r

/-- **At a position without preimages the transported map is a total equivalence.** -/
theorem isHomologyEquiv_of_fibre_empty (h : fibre (φ.hom.app (op ⦋0⦌)).indexHom j = ∅)
    (h' : fibre (φ'.hom.app (op ⦋0⦌)).indexHom j' = ∅) :
    IsHomologyEquiv (X'.totalDifferential j) (Y'.totalDifferential j') (totalHomAt w' hj) := by
  refine .of_bijective (totalHomAt_totalDifferential w' hj) (totalHom_bijective _ fun n => ?_)
  obtain ⟨b, hb⟩ := ModuleTuple.exists_basis_of_fibre_eq_empty (X.property.2.2 n) _ (hφ n)
    (fibre_app_eq_empty φ j n h)
  obtain ⟨b', hb'⟩ := ModuleTuple.exists_basis_of_fibre_eq_empty (Y.property.2.2 n) _ (hφ' n)
    (fibre_app_eq_empty φ' j' n h')
  let x : ∀ c, ((X.obj.obj n).obj c).Homog := fun c => ((X.obj.obj n).obj c).zeroHomog
  let f := φ.hom.app n ≫ w'.hom.app n
  have hf : fibre f.indexHom (Y'.positionAt j' n) = ∅ := by
    refine Finset.eq_empty_of_forall_notMem fun c hc => ?_
    obtain ⟨i, hi, hi'⟩ := Option.bind_eq_some_iff.1 (mem_fibre.1 hc)
    obtain rfl : i = X'.positionAt j n :=
      Finset.mem_singleton.1 (fibre_app_positionAt w' hj n ▸ mem_fibre.2 hi')
    exact Finset.notMem_empty c (fibre_app_eq_empty φ j n h ▸ mem_fibre.2 hi)
  have key : levelHom w' hj n (b PUnit.unit) = b' PUnit.unit := by
    have e₁ : (f.maps (Y'.positionAt j' n)).toFun x = levelHom w' hj n (b PUnit.unit) := by
      have h₀ : crossing (φ.hom.app n).indexHom (fibre f.indexHom (Y'.positionAt j' n))
          (fun c => (x c).degree) = 0 :=
        crossing_eq_zero _ fun c hc => absurd hc (hf ▸ Finset.notMem_empty c)
      change ((crossing (φ.hom.app n).indexHom (fibre f.indexHom (Y'.positionAt j' n))
        fun c => (x c).degree).negOnePow : ℤ) •
          ((w'.hom.app n).maps (Y'.positionAt j' n)).toFun
            (MultilinearMap.values (φ.hom.app n).maps x) = _
      rw [h₀, Int.negOnePow_zero, Units.val_one, one_smul,
        MultilinearMap.toFun_eq_extend _ (fibre_app_positionAt w' hj n)]
      exact congrArg (levelHom w' hj n) (hb x).symm
    have e₂ : f = w.hom.app n ≫ φ'.hom.app n :=
      congrArg (fun g : X ⟶ Y' => g.hom.app n) hcomm
    rw [← e₁, hb' (MultilinearMap.values (w.hom.app n).maps x)]
    clear_value f
    subst e₂
    have h₀ : crossing (w.hom.app n).indexHom
        (fibre (w.hom.app n ≫ φ'.hom.app n).indexHom (Y'.positionAt j' n))
        (fun c => (x c).degree) = 0 :=
      crossing_eq_zero _ fun c hc => absurd hc (hf ▸ Finset.notMem_empty c)
    change ((crossing (w.hom.app n).indexHom
      (fibre (w.hom.app n ≫ φ'.hom.app n).indexHom (Y'.positionAt j' n))
      fun c => (x c).degree).negOnePow : ℤ) • _ = _
    rw [h₀, Int.negOnePow_zero, Units.val_one, one_smul]
  let b₁ : Module.Basis PUnit (X'.simplicialRing.obj n) ((X'.moduleAt j).obj n) := b
  let b₀ : Module.Basis PUnit (X'.simplicialRing.obj n) ((restrictAt w' j').obj n) :=
    restrictBasis w' (hw'r n) b'
  let L : (X'.moduleAt j).obj n →ₗ[X'.simplicialRing.obj n] (restrictAt w' j').obj n :=
    ((homAt w' hj).app n).hom
  have hL : L = (b₁.equiv b₀ (Equiv.refl _)).toLinearMap := b₁.ext fun i =>
    key.trans ((restrictBasis_apply w' (hw'r n) b' i).symm.trans
      (b₁.equiv_apply i b₀ (Equiv.refl _)).symm)
  change Function.Bijective L
  rw [hL]
  exact (b₁.equiv b₀ (Equiv.refl _)).bijective

variable {a : Fin (X.obj.obj (op ⦋0⦌)).index.card} {a' : Fin (Y.obj.obj (op ⦋0⦌)).index.card}
  (ha : fibre (w.hom.app (op ⦋0⦌)).indexHom a' = {a})
include hwr

omit hφ hφ' hwr hw'r in
/-- The square at positions. -/
theorem levelHom_square (h : fibre (φ.hom.app (op ⦋0⦌)).indexHom j = {a})
    (h' : fibre (φ'.hom.app (op ⦋0⦌)).indexHom j' = {a'}) (n : SimplexCategoryᵒᵖ)
    (x : ((X.obj.obj n).obj (X.positionAt a n)).carrier) :
    levelHom w' hj n (levelHom φ h n x) = levelHom φ' h' n (levelHom w ha n x) := by
  have h₁ : fibre ((φ ≫ w').hom.app (op ⦋0⦌)).indexHom j' = {a} :=
    ModuleTuple.fibre_comp_eq_singleton _ _ h hj
  have h₂ : fibre ((w ≫ φ').hom.app (op ⦋0⦌)).indexHom j' = {a} :=
    ModuleTuple.fibre_comp_eq_singleton _ _ ha h'
  have key : ∀ (g g' : X ⟶ Y') (_ : g = g') (hg : fibre (g.hom.app (op ⦋0⦌)).indexHom j' = {a})
      (hg' : fibre (g'.hom.app (op ⦋0⦌)).indexHom j' = {a}),
      levelHom g hg n x = levelHom g' hg' n x := by
    rintro g _ rfl hg hg'
    rfl
  exact ((levelHom_comp φ w' h hj h₁ n x).symm.trans (key _ _ hcomm h₁ h₂)).trans
    (levelHom_comp w φ' ha h' h₂ n x)

omit hφ hφ' hwr hw'r in
/-- The square of maps of rings. -/
theorem ringMap_square (n : SimplexCategoryᵒᵖ) (r : X.simplicialRing.obj n) :
    (ringMap φ').app n ((ringMap w).app n r) = (ringMap w').app n ((ringMap φ).app n r) :=
  ConcreteCategory.congr_hom ((NatTrans.comp_app (ringMap w) (ringMap φ') n).symm.trans
    ((congrArg (fun θ => θ.app n) ((ringMap_comp w φ').symm.trans
      ((congrArg ringMap hcomm.symm).trans (ringMap_comp φ w')))).trans
        (NatTrans.comp_app (ringMap φ) (ringMap w') n))) r

omit hφ hφ' hwr hw'r in
/-- The map to the transported module at a position with one preimage, over the source rings. -/
noncomputable def restrictedHomAt (hc : φ ≫ w' = w ≫ φ')
    (h' : fibre (φ'.hom.app (op ⦋0⦌)).indexHom j' = {a'}) :
    restrictAt w a' ⟶ (PresheafOfModules.restrictScalars (ringMap φ)).obj (restrictAt w' j') :=
  PresheafOfModules.homMk
    { app := fun n => AddCommGrpCat.ofHom (levelHom φ' h' n)
      naturality := fun _ _ f => AddCommGrpCat.ext fun y => levelHom_naturality φ' h' f y }
    fun n r y => (MultilinearMap.extend_smul _ (fibre_app_positionAt φ' h' n) _ y).trans
      (congrArg (fun s : (Y'.obj.obj n).alg.obj.carrier => s • levelHom φ' h' n y)
        (ringMap_square hc n r))

omit hφ hφ' hwr hw'r in
theorem differential_comp_restrictedHomAt (h' : fibre (φ'.hom.app (op ⦋0⦌)).indexHom j' = {a'}) :
    restrictDifferential w a' ≫ restrictedHomAt hcomm h' = restrictedHomAt hcomm h' ≫
      (PresheafOfModules.restrictScalars (ringMap φ)).map (restrictDifferential w' j') :=
  PresheafOfModules.hom_ext fun n => ModuleCat.hom_ext (LinearMap.ext fun y =>
    MultilinearMap.extend_d _ (fibre_app_positionAt φ' h' n) y)

omit hφ hφ' hwr hw'r in
/-- The square of maps of modules at positions with one preimage. -/
theorem homAt_square (h : fibre (φ.hom.app (op ⦋0⦌)).indexHom j = {a})
    (h' : fibre (φ'.hom.app (op ⦋0⦌)).indexHom j' = {a'}) :
    homAt φ h ≫ (PresheafOfModules.restrictScalars (ringMap φ)).map (homAt w' hj) =
      homAt w ha ≫ restrictedHomAt hcomm h' :=
  PresheafOfModules.hom_ext fun n => ModuleCat.hom_ext (LinearMap.ext fun x =>
    levelHom_square hcomm hj ha h h' n x)

omit hφ' hcomm hwr hw'r in
/-- The base change at a position with one preimage is bijective. -/
theorem smulHom_homAt_bijective (h : fibre (φ.hom.app (op ⦋0⦌)).indexHom j = {a})
    (n : SimplexCategoryᵒᵖ) :
    Function.Bijective ((smulHom (ringMap φ) (homAt φ h)).app n) := by
  obtain ⟨ι, e, b, hb⟩ := ModuleTuple.exists_basis_of_fibre_eq_singleton (X.property.2.2 n) _
    (hφ n) (fibre_app_positionAt φ h n)
  exact smulHom_bijective (ringMap φ) (homAt φ h) e b fun i => (hb i).symm

omit hφ in
theorem smulHom_restrictedHomAt_bijective
    (h' : fibre (φ'.hom.app (op ⦋0⦌)).indexHom j' = {a'}) (n : SimplexCategoryᵒᵖ) :
    Function.Bijective ((smulHom (ringMap φ) (restrictedHomAt hcomm h')).app n) := by
  obtain ⟨ι, e, b, hb⟩ := ModuleTuple.exists_basis_of_fibre_eq_singleton (Y.property.2.2 n) _
    (hφ' n) (fibre_app_positionAt φ' h' n)
  refine smulHom_bijective (ringMap φ) (restrictedHomAt hcomm h') (restrictBasis w (hwr n) e)
    (restrictBasis w' (hw'r n) b) fun i => ?_
  rw [restrictBasis_apply, restrictBasis_apply]
  exact (hb i).symm

/-- **At a position with one preimage the transported map is a total equivalence.** -/
theorem isHomologyEquiv_of_fibre_singleton (h : fibre (φ.hom.app (op ⦋0⦌)).indexHom j = {a})
    (h' : fibre (φ'.hom.app (op ⦋0⦌)).indexHom j' = {a'})
    (hq : IsHomologyEquiv (X.totalDifferential a) (Y.totalDifferential a') (totalHomAt w ha)) :
    IsHomologyEquiv (X'.totalDifferential j) (Y'.totalDifferential j') (totalHomAt w' hj) := by
  rw [← isTotalQuasiIsoAt_iff w' hj, ← isTotalEquiv_homAt_iff w' hj]
  rw [← isTotalQuasiIsoAt_iff w ha, ← isTotalEquiv_homAt_iff w ha] at hq
  exact hq.baseChange (v := ringMap φ) (X.isLevelwiseSemifree_moduleAt a)
    (isLevelwiseSemifree_restrictAt w hwr a') (differentialAt_comp_homAt w ha)
    (signAt_comp_homAt w ha) (differentialAt_comp_homAt φ h)
    (differential_comp_restrictedHomAt hcomm h') (homAt_square hcomm hj ha h h')
    (smulHom_homAt_bijective hφ h)
    (smulHom_restrictedHomAt_bijective hφ' hcomm hwr hw'r h')

end SimplicialModuleTuple

end DerivedGeometry
