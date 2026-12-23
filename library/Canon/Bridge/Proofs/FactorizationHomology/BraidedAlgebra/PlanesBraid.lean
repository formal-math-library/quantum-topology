/-
The two turns of planes, read as the braiding and the twist.
-/
import Canon.Bridge.Proofs.FactorizationHomology.BraidedAlgebra.PlanesLaws
import Canon.Bridge.Proofs.FactorizationHomology.IntervalModule.StandardPlanes

/-!
# Braiding and twist on planes

Read at the standard embeddings of planes, the half turn of two planes is the braiding and the
full turn of one plane is the twist.

## Main results

* `FactorizationHomology.Bridge.HalfPlane.ValComparison.braid_planes`, `twist_planes`.
-/

universe w v u u₀

open CategoryTheory MonoidalCategory Canon InfinityCat InfinityCat.OperadicNerve

noncomputable section

namespace FactorizationHomology.Bridge

open Disk2Op

/-- The half turn of the two halves, on planes. -/
def halfTurnPath :
    Path ((configHom.{u₀} (s := 2) (r := 1)) (Canon.DiscConfiguration.pair 0))
      (swapMap.toHom ≫ (configHom (s := 2) (r := 1)) (Canon.DiscConfiguration.pair 0)) :=
  (tamePath (H := halfTurnMotion)
    (isTame_spreadConfig (Canon.DiscMotion.halfTurn 0).target_eq
      (Canon.DiscMotion.halfTurn 0).continuous_centre
      (Canon.DiscMotion.halfTurn 0).continuous_scale)).cast
    (by rw [halfTurnMotion, config_halfTurn_zero]; rfl)
    (by rw [halfTurnMotion, config_halfTurn_one, spreadConfig_compConfig,
          spreadConfig_relabel_swapFirst, PlanesEmbedding.toHom_comp]; rfl)

/-- Two planes exchanged, from the halves to the half-planes. -/
def swapEndPath :
    Path (swapMap.toHom.{u₀} ≫
        (configHom (s := 2) (r := 1)) (Canon.DiscConfiguration.pair 0))
      (swapMap.toHom ≫ mulMap.toHom) :=
  (tamePath (H := halfTurnEnd) ((isTame_const _).comp isTame_pairFamily)).cast
    (by rw [halfTurnEnd, pairFamily_zero, spreadConfig_relabel_swapFirst,
          PlanesEmbedding.toHom_comp]; rfl)
    (by rw [halfTurnEnd, pairFamily_one, spreadConfig_relabel_swapFirst,
          PlanesEmbedding.toHom_comp])

end FactorizationHomology.Bridge

namespace FactorizationHomology.Bridge.HalfPlane

open Disk2Op

variable {k : Type w} [CommRing k] {A : Type u} [Category.{v} A] [MonoidalCategory A]
  [BraidedCategory A] [BalancedBraided A] [Preadditive A] [Linear k A]
  {σ : DiscCocone k A A orientation} {ψ : σ.oneDisc whole ≅ 𝟭 A}

/-- An equation at a loop of the whole disc, through a cast. -/
theorem app_loop_cast {m : ℕ} {f g : Mor m 1} (P : Path f f) (e : f = g)
    {L : (Fin m → A) ⥤ (Fin 1 → A)} (R : (Val σ m 1).obj ⟨g⟩ ≅ L) (x : Fin m → A)
    (φ : L.obj x 0 ⟶ L.obj x 0)
    (hR : ((Val σ m 1).map (X := ⟨g⟩) (Y := ⟨g⟩)
        (Path.Homotopic.Quotient.mk (P.cast e.symm e.symm))).app x 0 ≫
      R.hom.app x 0 = R.hom.app x 0 ≫ φ) :
    (moveRead P (castRead e R)).hom.app x 0 = (castRead e R).hom.app x 0 ≫ φ := by
  subst e
  rw [castRead_rfl, moveRead_app]
  exact hR

namespace ValComparison

variable (V : ValComparison σ ψ)

/-- Exchange and multiplication at round discs. -/
theorem planesMor_swapEnd (hs : planesMor swapMap.toHom.{u₀} = relabelMor (swapFirst 0)) :
    planesMor (swapMap.toHom.{u₀} ≫
      (configHom (s := 2) (r := 1)) (DiscConfiguration.pair 0)) = braidRightMor :=
  (planesMor_comp _ _).trans (congrArg₂ Mor.comp hs (planesMor_spreadConfig _))

/-- Exchange and multiplication are the round ones, moved. -/
theorem planesComp_swap (hs : planesMor swapMap.toHom.{u₀} = relabelMor (swapFirst 0)) :
    V.planesComp (castRead hs (relabelAtMor σ ψ (swapFirst 0))) (mulRead σ ψ) rfl =
      moveRead (planesPath swapEndPath).symm
        (castRead (planesMor_swapEnd hs) V.readBraidRight) := by
  refine (V.planesComp_move_right pairBack swapEndPath.symm (fun t => ?_) _
    (configRead _ (mergeAt σ ψ 0))).trans (congrArg (moveRead _) ?_)
  · refine (PlanesEmbedding.toHom_comp _ _).trans ?_
    rw [spreadConfig_relabel_swapFirst]
    rfl
  · exact V.planesComp_castRead hs (planesMor_spreadConfig _) _ _ rfl

/-- The half turn at any readings, paths and morphisms: they are variables, so that the kernel
does not evaluate them. -/
theorem braid_square {a b u : planes.{u₀} 2 ⟶ planes.{u₀} 1} {s : planes.{u₀} 2 ⟶ planes.{u₀} 2}
    {p : Path a b} {p' : Path a u} {q : Path b (CategoryStruct.comp (Y := planes 2) s u)}
    (q' : Path u (CategoryStruct.comp (Y := planes 2) s u))
    (h : pathClass p ≫ pathClass q = pathClass p' ≫ pathClass q') {g g' : Mor 2 1}
    (ea : planesMor a = g) (eb : planesMor b = g')
    (P : Path g g') (hp : ∀ t, planesMor (p t) = P t)
    (hs : planesMor s = relabelMor (swapFirst 0))
    (R : (Val σ (0 + 2) (0 + 1)).obj ⟨g⟩ ≅ DiscTuple.merge A 0)
    (R' : (Val σ 2 1).obj ⟨g'⟩ ≅
      inertLabel _ (Mor.isInert_equiv (swapFirst 0)) ⋙ DiscTuple.merge A 0)
    (R₁ : (Val σ 2 1).obj ⟨planesMor u⟩ ≅ DiscTuple.merge A 0)
    (h₁ : R₁ = moveRead (planesPath p').symm (castRead ea R))
    (h₂ : V.planesComp (castRead hs (relabelAtMor σ ψ (swapFirst 0))) R₁ rfl =
      moveRead (planesPath q).symm (castRead eb R'))
    (x : Fin 2 → A)
    (hR : ((Val σ 2 1).map (X := ⟨g⟩) (Y := ⟨g'⟩) (Path.Homotopic.Quotient.mk P)).app x 0 ≫
        R'.hom.app x 0 =
      R.hom.app x 0 ≫ (β_ (x 0) (x 1)).hom ≫ eqToHom (braidRight_label x)) :
    ((moveRead (planesPath (φ := u) (φ' := CategoryStruct.comp (Y := planes 2) s u) q')
        (V.planesComp (castRead hs (relabelAtMor σ ψ (swapFirst 0))) R₁ rfl)).hom.app x 0 : _ ⟶ _) =
      R₁.hom.app x 0 ≫ (β_ (x 0) (x 1)).hom ≫ eqToHom (braidRight_label x) :=
  app_square h ea eb P hp h₁ h₂ x _ hR

/-- The half turn of two planes is the braiding. -/
theorem braid_planes (hs : planesMor swapMap.toHom.{u₀} = relabelMor (swapFirst 0))
    (x : Fin 2 → A) :
    ((moveRead (planesPath (φ := mulMap.toHom)
          (φ' := CategoryStruct.comp (Y := planes 2) swapMap.toHom mulMap.toHom)
          planesHalfTurnPath.{u₀})
        (V.planesComp (castRead hs (relabelAtMor σ ψ (swapFirst 0)))
          (mulRead σ ψ) rfl)).hom.app x 0 : _ ⟶ _) =
      (mulRead σ ψ).hom.app x 0 ≫ (β_ (x 0) (x 1)).hom ≫ eqToHom (braidRight_label x) :=
  V.braid_square planesHalfTurnPath
    (pathClass_halfTurn halfTurnPath swapEndPath pairBack.symm planesHalfTurnPath
      (fun _ => rfl) (fun _ => rfl)
      (fun t => congrArg (fun x => (pairFamily x).toHom) (unitInterval.symm_symm t))
      (fun _ => rfl))
    (g := pairMor 0) (planesMor_spreadConfig (DiscConfiguration.pair 0)) (planesMor_swapEnd hs)
    ((planesPath halfTurnPath.{u₀}).cast (planesMor_spreadConfig _).symm
      (planesMor_swapEnd hs).symm)
    (fun _ => rfl) hs (mergeAt σ ψ 0) V.readBraidRight (mulRead σ ψ)
    (congrArg (fun p => moveRead p (configRead _ (mergeAt σ ψ 0)))
      (Path.symm_symm (planesPath pairBack.{u₀})).symm)
    (V.planesComp_swap hs) x
    (V.braid_top _ (fun t => planesMor_spreadConfig ((DiscMotion.halfTurn 0).config t)) x)

/-- The full turn of a plane is the twist. -/
theorem twist_planes (x : Fin 1 → A) :
    ((moveRead (planesPath (φ := 𝟙 (planes 1)) (φ' := 𝟙 (planes 1)) planesFullTurnPath.{u₀})
        (castRead (planesMor_id.{u₀} 1) (idAt σ ψ 1))).hom.app x 0 : _ ⟶ _) =
      (castRead (planesMor_id.{u₀} 1) (idAt σ ψ 1)).hom.app x 0 ≫
        (BalancedBraided.twist (x 0)).hom :=
  app_loop_cast (planesPath (φ := 𝟙 (planes 1)) (φ' := 𝟙 (planes 1)) planesFullTurnPath.{u₀})
    (planesMor_id 1) (idAt σ ψ 1) x _
    (twist_top _ (fun t => (congrArg (fun e => planesMor (PlanesEmbedding.toHom e))
      (spreadConfig_fullTurn t).symm).trans
        (planesMor_spreadConfig ((DiscMotion.fullTurn 0).config t))) x)

end ValComparison

end FactorizationHomology.Bridge.HalfPlane

end
