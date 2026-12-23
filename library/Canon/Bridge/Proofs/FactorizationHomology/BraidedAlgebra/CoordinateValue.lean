/-
The coordinates of configurations inside several discs, from a cocone of the half plane.
-/
import Canon.Bridge.Proofs.FactorizationHomology.BraidedAlgebra.ConfigModel
import Canon.Bridge.Proofs.FactorizationHomology.BraidedAlgebra.PlanesReadings
import Canon.Bridge.Proofs.FactorizationHomology.DiscSystems.Value

/-!
# Coordinates of configurations inside several discs

A cocone of the half plane gives to configurations of round discs inside `n` discs a value with
`n` coordinates: in each disc the value at the small discs inside it. Renumbering, splitting and
forgetting act on it through the operations of the cocone.

## Main definitions

* `HalfPlane.ofConfigMap`: configurations as morphisms of families of half planes, continuously.
* `HalfPlane.coordValue`, `HalfPlane.coordOps`: the value and its operations.

## Main results

* `HalfPlane.ofConfig_compConfig`: composition is preserved.
-/

open CategoryTheory MonoidalCategory Canon

noncomputable section

namespace FactorizationHomology.Bridge.HalfPlane

universe w v u vE uE

/-- Configurations as morphisms of families of half planes, continuously. -/
def ofConfigMap {s r : ℕ} : C(DiscConfiguration s r, Mor s r) :=
  ⟨Mor.ofConfig, (planesMor.{0}.continuous.comp configHom.{0}.continuous).congr
    planesMor_spreadConfig⟩

/-- Composites of configurations go to composites. -/
theorem ofConfig_compConfig {q s r : ℕ} (c : DiscConfiguration q s) (d : DiscConfiguration s r) :
    Mor.ofConfig (compConfig c d) = (Mor.ofConfig c).comp (Mor.ofConfig d) :=
  ((planesMor_spreadConfig.{0} _).symm.trans ((congrArg planesMor (configHom_comp c d)).symm.trans
    (planesMor_comp _ _))).trans (congrArg₂ Mor.comp (planesMor_spreadConfig c)
      (planesMor_spreadConfig d))

/-- Precomposition with a configuration, as precomposition of morphisms. -/
theorem map_pre_ofConfig {n s r : ℕ} (c : DiscConfiguration s r) {a : Mor s r}
    (ha : Mor.ofConfig c = a) :
    (DiscSystem.conf n).preFunctor c ⋙ FundamentalGroupoid.map ofConfigMap =
      FundamentalGroupoid.map ofConfigMap ⋙ FundamentalGroupoid.map (Mor.preMap a) := by
  subst ha
  rw [← FundamentalGroupoid.map_comp, ← FundamentalGroupoid.map_comp]
  exact congrArg FundamentalGroupoid.map (ContinuousMap.ext fun d => ofConfig_compConfig c d)

variable {k : Type w} [CommRing k] {A : Type u} [Category.{v} A] [MonoidalCategory A]
  [BraidedCategory A] [BalancedBraided A] [Preadditive A] [Linear k A]
  {E : Type uE} [Category.{vE} E] [Preadditive E] [Linear k E]
  (σ : DiscCocone k A E orientation) {n r s : ℕ}

/-- The values at configurations inside `n` discs, disc by disc. -/
abbrev coordValue (n : ℕ) : DiscSystem.Value (DiscSystem.conf n) A (Fin n → E) :=
  fun r => FundamentalGroupoid.map ofConfigMap ⋙ Val σ r n

/-- An iso of values along precomposition, at configurations. -/
def coordStep (c : DiscConfiguration s r) {a : Mor s r} (ha : Mor.ofConfig c = a)
    {L : (Fin s → A) ⥤ (Fin r → A)}
    (i : FundamentalGroupoid.map (Mor.preMap a) ⋙ Val σ s n ≅
      Val σ r n ⋙ (Functor.whiskeringLeft _ _ (Fin n → E)).obj L) :
    (DiscSystem.conf n).preFunctor c ⋙ coordValue σ n s ≅
      coordValue σ n r ⋙ (Functor.whiskeringLeft _ _ (Fin n → E)).obj L :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (eqToIso (map_pre_ofConfig c ha)) _ ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ i ≪≫ (Functor.associator _ _ _).symm

theorem coordStep_app (c : DiscConfiguration s r) {a : Mor s r} (ha : Mor.ofConfig c = a)
    {L : (Fin s → A) ⥤ (Fin r → A)}
    (i : FundamentalGroupoid.map (Mor.preMap a) ⋙ Val σ s n ≅
      Val σ r n ⋙ (Functor.whiskeringLeft _ _ (Fin n → E)).obj L)
    (d : DiscConfiguration r n) (X : Fin s → A) :
    ((coordStep σ c ha i).hom.app ⟨d⟩).app X =
      eqToHom (congrArg (fun g => ((Val σ s n).obj ⟨g⟩).obj X)
        (((ofConfig_compConfig c d).trans (congrArg (Mor.comp · _) ha)) :
          Mor.ofConfig (compConfig c d) = a.comp (Mor.ofConfig d))) ≫
      (i.hom.app ⟨Mor.ofConfig d⟩).app X := by
  dsimp only [coordStep, Iso.trans_hom, NatTrans.comp_app, Iso.symm_hom, eqToIso.hom,
    Functor.isoWhiskerRight_hom, Functor.isoWhiskerLeft_hom, Functor.whiskerRight_app,
    Functor.whiskerLeft_app, Functor.associator_inv_app, Functor.associator_hom_app]
  rw [eqToHom_app, eqToHom_map]
  simp
  rfl

/-- The renumbering of labels after keeping the sources of a permutation is the identity. -/
def relabelInertIso (τ : Equiv.Perm (Fin r)) :
    DiscTuple.relabel A τ ⋙ inertLabel (fun i => some (τ i)) (Mor.isInert_equiv τ) ≅ 𝟭 _ :=
  NatIso.ofComponents (fun X => Pi.isoMk fun j => eqToIso (congrArg X (Option.some_injective _
    (Mor.isInert_equiv τ j).choose_spec.1))) fun {X Y} f => funext fun j => by
    have key : ∀ {a b : Fin r} (e : a = b), f a ≫ eqToHom (congrArg Y e) =
        eqToHom (congrArg X e) ≫ f b := fun e => by subst e; simp
    exact key (Option.some_injective _ (Mor.isInert_equiv τ j).choose_spec.1)

/-- The operations on the coordinates. -/
def coordOps (n : ℕ) : DiscSystem.Ops (coordValue σ n) where
  relabel {r} τ :=
    (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (coordStep σ (DiscConfiguration.relabel τ) (ofConfig_relabel τ)
        (inertIso σ (fun i => some (τ i)) (Mor.isInert_equiv τ))) _ ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft (coordValue σ n r)
        ((Functor.whiskeringLeft _ _ (Fin n → E)).mapIso (relabelInertIso τ) ≪≫
          Functor.whiskeringLeftObjIdIso) ≪≫
      Functor.rightUnitor _
  fuse r := coordStep σ (DiscConfiguration.pair r) rfl (pairIso σ r)
  unit r := coordStep σ (DiscConfiguration.drop r) rfl (dropIso σ r)

end FactorizationHomology.Bridge.HalfPlane

end
