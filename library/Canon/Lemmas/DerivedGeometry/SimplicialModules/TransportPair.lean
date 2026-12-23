import Canon.Lemmas.Algebra.SimplicialModules.WhiskerLeft
import Canon.Lemmas.DerivedGeometry.SimplicialModules.PairHom

/-!
# Transport of total quasi-isomorphisms to a position with two preimages

At a position with two preimages a lift is the tensor product of the modules at the two, and
tensor products of levelwise semifree modules keep maps that are bijective on the homology of
totalizations.

## Main results

* `DerivedGeometry.SimplicialModuleTuple.isHomologyEquiv_of_fibre_pair`.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory InfinityCat DerivedGeometry.Koszul
  SimplicialDifferential TensorProduct

namespace DerivedGeometry.SimplicialModuleTuple

variable {k : Type u} [CommRing k]

section Restrict

variable {X Y : SimplicialModuleTuple k} (h : X ⟶ Y)
  (b : Fin (Y.obj.obj (op ⦋0⦌)).index.card)

theorem restrictEven_comp_self : restrictEven h b ≫ restrictEven h b = restrictEven h b := by
  rw [← Functor.map_comp, Y.evenAt_comp_self b]

theorem restrictEven_comp_differential :
    restrictEven h b ≫ restrictDifferential h b =
      restrictDifferential h b ≫ (𝟙 _ - restrictEven h b) := by
  rw [← Functor.map_comp, Y.evenAt_comp_differentialAt b, Functor.map_comp, Functor.map_sub,
    CategoryTheory.Functor.map_id]

theorem restrictEven_sub :
    restrictEven h b - (𝟙 _ - restrictEven h b) = restrictSign h b := by
  rw [← CategoryTheory.Functor.map_id, ← Functor.map_sub, ← Functor.map_sub, Y.evenAt_sub b]

end Restrict

variable {X X' Y Y' : SimplicialModuleTuple k} {φ : X ⟶ X'}
  {φ' : Y ⟶ Y'} {w : X ⟶ Y} {w' : X' ⟶ Y'}
  (hφ : ∀ n, ModuleTuple.IsLevelLift (φ.hom.app n))
  (hφ' : ∀ n, ModuleTuple.IsLevelLift (φ'.hom.app n))
  (hcomm : φ ≫ w' = w ≫ φ')
  (hwr : ∀ n, Function.Bijective ((ringMap w).app n))
  (hw'r : ∀ n, Function.Bijective ((ringMap w').app n))
  {j : Fin (X'.obj.obj (op ⦋0⦌)).index.card} {j' : Fin (Y'.obj.obj (op ⦋0⦌)).index.card}
  (hj : fibre (w'.hom.app (op ⦋0⦌)).indexHom j' = {j})

include hcomm hw'r in
/-- The rings of the last tuple are those of the first when the maps between them are. -/
theorem ringMap_comp_bijective (hφr : ∀ n, Function.Bijective ((ringMap φ).app n))
    (n : SimplexCategoryᵒᵖ) : Function.Bijective ((ringMap (w ≫ φ')).app n) := by
  rw [← hcomm]
  exact (hw'r n).comp (hφr n)

include hcomm in
/-- The pairings commute with the maps at the positions. -/
theorem levelHom_pairValue {a₁ a₂ : Fin (X.obj.obj (op ⦋0⦌)).index.card}
    {a₁' a₂' : Fin (Y.obj.obj (op ⦋0⦌)).index.card} (hlt : a₁ < a₂) (hlt' : a₁' < a₂')
    (ha₁ : fibre (w.hom.app (op ⦋0⦌)).indexHom a₁' = {a₁})
    (ha₂ : fibre (w.hom.app (op ⦋0⦌)).indexHom a₂' = {a₂})
    (h : fibre (φ.hom.app (op ⦋0⦌)).indexHom j = {a₁, a₂})
    (h' : fibre (φ'.hom.app (op ⦋0⦌)).indexHom j' = {a₁', a₂'}) (n : SimplexCategoryᵒᵖ)
    (u : ((X.obj.obj n).obj (X.positionAt a₁ n)).carrier)
    (v : ((X.obj.obj n).obj (X.positionAt a₂ n)).carrier) :
    levelHom w' hj n (pairValue φ h hlt n u v) =
      pairValue φ' h' hlt' n (levelHom w ha₁ n u) (levelHom w ha₂ n v) := by
  have key : ∀ (g g' : X.obj.obj n ⟶ Y'.obj.obj n) (_ : g = g')
      (hg : fibre g.indexHom (Y'.positionAt j' n) = {X.positionAt a₁ n, X.positionAt a₂ n})
      (hg' : fibre g'.indexHom (Y'.positionAt j' n) = {X.positionAt a₁ n, X.positionAt a₂ n}),
      (g.maps (Y'.positionAt j' n)).extend₂ (hg.symm ▸ Finset.mem_insert_self _ _)
          (hg.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
          ((positionAt_lt_iff n).2 hlt).ne u v =
        (g'.maps (Y'.positionAt j' n)).extend₂ (hg'.symm ▸ Finset.mem_insert_self _ _)
          (hg'.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
          ((positionAt_lt_iff n).2 hlt).ne u v := by
    rintro g _ rfl hg hg'
    rfl
  have h₁ : fibre (φ.hom.app n ≫ w'.hom.app n).indexHom (Y'.positionAt j' n) =
      {X.positionAt a₁ n, X.positionAt a₂ n} :=
    fibre_comp_eq_pair' (fibre_app_eq_pair φ j n h) (fibre_app_positionAt w' hj n)
  have h₂ : fibre (w.hom.app n ≫ φ'.hom.app n).indexHom (Y'.positionAt j' n) =
      {X.positionAt a₁ n, X.positionAt a₂ n} :=
    fibre_comp_eq_pair (fibre_app_positionAt w ha₁ n) (fibre_app_positionAt w ha₂ n)
      (fibre_app_eq_pair φ' j' n h')
  refine (ModuleTuple.extend₂_comp_right (φ.hom.app n) (w'.hom.app n) (fibre_app_eq_pair φ j n h)
    ((positionAt_lt_iff n).2 hlt) (fibre_app_positionAt w' hj n) h₁ u v).symm.trans ?_
  refine (key _ _ (congrArg (fun t : X ⟶ Y' => t.hom.app n) hcomm) h₁ h₂).trans ?_
  exact ModuleTuple.extend₂_comp_left (w.hom.app n) (φ'.hom.app n) (fibre_app_positionAt w ha₁ n)
    (fibre_app_positionAt w ha₂ n) ((positionAt_lt_iff n).2 hlt) ((positionAt_lt_iff n).2 hlt')
    (fibre_app_eq_pair φ' j' n h') h₂ u v

include hφ hφ' hcomm hwr hw'r in
/-- **Transport to a position with two preimages.** -/
theorem isHomologyEquiv_of_fibre_pair (hφr : ∀ n, Function.Bijective ((ringMap φ).app n))
    {a₁ a₂ : Fin (X.obj.obj (op ⦋0⦌)).index.card} {a₁' a₂' : Fin (Y.obj.obj (op ⦋0⦌)).index.card}
    (hlt : a₁ < a₂) (hlt' : a₁' < a₂')
    (ha₁ : fibre (w.hom.app (op ⦋0⦌)).indexHom a₁' = {a₁})
    (ha₂ : fibre (w.hom.app (op ⦋0⦌)).indexHom a₂' = {a₂})
    (h : fibre (φ.hom.app (op ⦋0⦌)).indexHom j = {a₁, a₂})
    (h' : fibre (φ'.hom.app (op ⦋0⦌)).indexHom j' = {a₁', a₂'})
    (hq₁ : IsHomologyEquiv (X.totalDifferential a₁) (Y.totalDifferential a₁') (totalHomAt w ha₁))
    (hq₂ : IsHomologyEquiv (X.totalDifferential a₂) (Y.totalDifferential a₂')
      (totalHomAt w ha₂)) :
    IsHomologyEquiv (X'.totalDifferential j) (Y'.totalDifferential j') (totalHomAt w' hj) := by
  have hL₁ := isLevelwiseSemifree_restrictAt w hwr a₁'
  have hg₁ : IsTotalEquiv (homAt w ha₁) (X.differentialAt a₁) (restrictDifferential w a₁') := hq₁
  have hg₂ : IsTotalEquiv (homAt w ha₂) (X.differentialAt a₂) (restrictDifferential w a₂') := hq₂
  have hr := hg₁.whiskerRight (N := X.moduleAt a₂) (X.isLevelwiseSemifree_moduleAt a₁) hL₁
    (differentialAt_comp_homAt w ha₁) (signAt_comp_homAt w ha₁) (X.differentialAt_comp_self a₂)
  have hl := hg₂.whiskerLeft (K := restrictAt w a₁') hL₁.d_d hL₁.e_e hL₁.e_d
    (X.isLevelwiseSemifree_moduleAt a₂) (isLevelwiseSemifree_restrictAt w hwr a₂')
    (X.evenAt_comp_self a₂) (restrictEven_comp_self w a₂') (X.evenAt_comp_differentialAt a₂)
    (restrictEven_comp_differential w a₂') (X.evenAt_sub a₂) (restrictEven_sub w a₂')
    (differentialAt_comp_homAt w ha₂) (evenAt_comp_homAt w ha₂)
  have hr' := tensor_differential_comp_whiskerRight (N := X.moduleAt a₂)
    (δ := X.differentialAt a₂) (differentialAt_comp_homAt w ha₁) (signAt_comp_homAt w ha₁)
  have hl' : (restrictDifferential w a₁' ▷ X.moduleAt a₂ +
        restrictSign w a₁' ⊗ₘ X.differentialAt a₂) ≫ (restrictAt w a₁' ◁ homAt w ha₂) =
      (restrictAt w a₁' ◁ homAt w ha₂) ≫ (restrictDifferential w a₁' ▷ restrictAt w a₂' +
        restrictSign w a₁' ⊗ₘ restrictDifferential w a₂') := by
    rw [Preadditive.add_comp, Preadditive.comp_add, ← whisker_exchange, ← id_tensorHom,
      tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, differentialAt_comp_homAt w ha₂,
      Category.id_comp, Category.comp_id]
  have hbr : ∀ n, Function.Bijective ((ringMap (w ≫ φ')).app n) :=
    ringMap_comp_bijective hcomm hw'r hφr
  have hc := IsHomologyEquiv.comp (totalHom_totalMap _ _ _ _ hr') (totalHom_totalMap _ _ _ _ hl')
    hr hl
  have hF := totalHom_totalMap _ _ _ _ (differential_comp_pairHom φ h hlt)
  have hF' := totalHom_totalMap _ _ _ _ (differential_comp_pairHomRestrict φ' h' hlt' w)
  have hb := totalHom_bijective _ (pairHom_bijective h hlt hφ hφr)
  have hb' := totalHom_bijective _ (pairHomRestrict_bijective h' hlt' hφ' w hwr hbr)
  refine IsHomologyEquiv.of_square hb hb' hF hF' (fun x => ?_) hc
  refine DFinsupp.ext fun p => ?_
  refine (totalHom_apply (X'.moduleAt j) (homAt w' hj) _ p).trans ?_
  refine Eq.trans ?_ (totalHom_apply _ (pairHomRestrict φ' h' hlt' w) _ p).symm
  let P : (X.moduleAt a₁ ⊗ X.moduleAt a₂).obj (op ⦋p⦌) →+
      ((Y'.obj.obj (op ⦋p⦌)).obj (Y'.positionAt j' (op ⦋p⦌))).carrier :=
    (levelHom w' hj (op ⦋p⦌)).comp
      ((pairHom φ h hlt).app (op ⦋p⦌)).hom.toAddMonoidHom
  let Q : (X.moduleAt a₁ ⊗ X.moduleAt a₂).obj (op ⦋p⦌) →+
      ((Y'.obj.obj (op ⦋p⦌)).obj (Y'.positionAt j' (op ⦋p⦌))).carrier :=
    ((pairHomRestrict φ' h' hlt' w).app (op ⦋p⦌)).hom.toAddMonoidHom.comp
      (((restrictAt w a₁' ◁ homAt w ha₂).app (op ⦋p⦌)).hom.toAddMonoidHom.comp
        ((homAt w ha₁ ▷ X.moduleAt a₂).app (op ⦋p⦌)).hom.toAddMonoidHom)
  have e : ∀ z, P z = Q z := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => exact (map_zero P).trans (map_zero Q).symm
    | add u v hu hv =>
      exact (map_add P u v).trans ((congrArg₂ (· + ·) hu hv).trans (map_add Q u v).symm)
    | tmul u v =>
      exact levelHom_pairValue hcomm hj hlt hlt' ha₁ ha₂ h h' (op ⦋p⦌) u v
  refine (congrArg (levelHom w' hj (op ⦋p⦌)) (totalHom_apply _ (pairHom φ h hlt) x p)).trans
    ((e (x p)).trans ?_)
  refine congrArg ((pairHomRestrict φ' h' hlt' w).app (op ⦋p⦌)) ?_
  exact ((totalHom_apply _ (restrictAt w a₁' ◁ homAt w ha₂) _ p).trans
    (congrArg ((restrictAt w a₁' ◁ homAt w ha₂).app (op ⦋p⦌))
      (totalHom_apply _ (homAt w ha₁ ▷ X.moduleAt a₂) x p))).symm

end DerivedGeometry.SimplicialModuleTuple
