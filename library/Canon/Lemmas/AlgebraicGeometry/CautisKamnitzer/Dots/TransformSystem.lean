/-
Restrictions over the charts on the products of two deformed diagrams.
-/
import Canon.AlgebraicGeometry.EquivariantSheaf.Pushforward
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Dots.DeformedLiftData
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Dots.DeformedThickening
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.TwistPushforward

/-!
# Restrictions over the charts on the products of two deformed diagrams

The systems of restrictions of modules to the charts of the first factor, as modules on the second,
commute with setting the parameters to zero, and carry multiplication by the parameter of the
second factor to multiplication by its parameter.  So a value is flat over the deformation if on
the module only the multiples of that parameter are killed by it.

## Main definitions and results

* `CautisKamnitzer.sndImageIso`
* `CautisKamnitzer.sndSystem_map_mulTwist`, `CautisKamnitzer.isFlat_sndSystem_obj`
-/

noncomputable section

open CategoryTheory DualNumber TrivSqZeroExt AlgebraicGeometry GradedRingDiagram

open scoped TensorProduct

namespace CautisKamnitzer

variable {N a b : ℕ} (ha : a < N) (hb : b < N) (c : Fin a → ℂ) (c' : Fin b → ℂ) (d : ℤ)
  (w : Fin 2 → ℤ)

/-- The restrictions over the charts of the first variety. -/
abbrev chartSndSystem :
    (chartPair ha hb d w).Modules ⥤
      Finset (Fin a → Fin 2) ⥤ (chartDiagram hb.le d w).Modules :=
  sndSystem (X := chartDiagram ha.le d w) (Y := chartDiagram hb.le d w) chartPos
    fun hS h => chartPos_mono hS h

/-- The restrictions over the charts of the first deformation. -/
abbrev deformedSndSystem :
    (deformedPair ha hb c c' d w).Modules ⥤
      Finset (Fin a → Fin 2) ⥤ (chartDeformation hb c' d w).Modules :=
  sndSystem (X := chartDeformation ha c d w) (Y := chartDeformation hb c' d w) chartPos
    fun hS h => chartPos_mono hS h

/-- Setting the parameters to zero keeps arrows placed over an open of the first factor. -/
theorem siteFunctor_map_siteHom {U U' : ChartSet a} (h : U ≤ U')
    {A B : (chartDeformation hb c' d w).Site} (f : A ⟶ B) :
    (deformedProductImage ha hb c c' d w).siteFunctor.map
        (siteHom (X := chartDeformation ha c d w) h f) =
      siteHom (X := chartDiagram ha.le d w) h
        ((chartDeformationImage hb c' d w).siteFunctor.map f) := by
  refine Subtype.ext ((deformedProductImage_app ha hb c c' d w (U', B.pos) _).trans ?_)
  refine (Algebra.TensorProduct.map_tmul _ _ _ _).trans ?_
  exact congrArg (· ⊗ₜ[ℂ] _) (map_one (fstHom ℂ (chartOverlap ha.le U') (chartOverlap ha.le U')))

/-- The values of a direct image are the direct images of the values. -/
def sndImageObjIso (M : (chartPair ha hb d w).Modules) (S : Finset (Fin a → Fin 2)) :
    ((deformedSndSystem ha hb c c' d w).obj
        ((deformedProductImage ha hb c c' d w).directImage.obj M)).obj S ≅
      (chartDeformationImage hb c' d w).directImage.obj
        (((chartSndSystem ha hb d w).obj M).obj S) :=
  ObjectProperty.isoMk _ (NatIso.ofComponents (fun _ => Iso.refl _) fun {_ _} f =>
    ModuleCat.hom_ext <| LinearMap.ext fun x => funext fun hS =>
      congrArg (fun g => M.obj.map g (x hS)) (siteFunctor_map_siteHom ha hb c c' d w le_rfl f))

/-- **Systems of direct images are direct images of systems.** -/
def sndImageIso :
    (deformedProductImage ha hb c c' d w).directImage ⋙ deformedSndSystem ha hb c c' d w ≅
      chartSndSystem ha hb d w ⋙
        (Functor.whiskeringRight _ _ _).obj (chartDeformationImage hb c' d w).directImage :=
  NatIso.ofComponents (fun M => NatIso.ofComponents (sndImageObjIso ha hb c c' d w M)
    fun {S T} h => ObjectProperty.hom_ext _ <| NatTrans.ext <| funext fun A =>
      ModuleCat.hom_ext <| LinearMap.ext fun x => sndAt_ext fun hT => by
        let P := (deformedProductImage ha hb c c' d w).directImage.obj M
        let hpos {S T : Finset (Fin a → Fin 2)} (hS : S.Nonempty) (h : S ⊆ T) :
            chartPos S ≤ chartPos T := chartPos_mono hS h
        let A' : (chartDiagram hb.le d w).Site :=
          (chartDeformationImage hb c' d w).siteFunctor.obj A
        let x' : (sndObj chartPos M S).obj.obj A' := x
        show sndAt ((sndTrans chartPos hpos P (leOfHom h)).hom.app A x) hT =
          sndAt ((sndTrans chartPos hpos M (leOfHom h)).hom.app A' x') hT
        by_cases hS : S.Nonempty
        · refine (sndTrans_apply chartPos hpos P _ hS hT A x).trans
            (Eq.trans ?_ (sndTrans_apply chartPos hpos M _ hS hT A' x').symm)
          refine congrArg (fun g => M.obj.map g (sndAt (M := M) (A := A') x' hS)) ?_
          exact (siteFunctor_map_siteHom ha hb c c' d w (hpos hS (leOfHom h)) (𝟙 A)).trans
            (congrArg (siteHom _) ((chartDeformationImage hb c' d w).siteFunctor.map_id A))
        · exact (sndTrans_apply_of_empty chartPos hpos P _ hS hT A x).trans
            (sndTrans_apply_of_empty chartPos hpos M _ hS hT A' x').symm)
    fun φ => NatTrans.ext <| funext fun S => ObjectProperty.hom_ext _ <| NatTrans.ext <|
      funext fun _ => ModuleCat.hom_ext <| LinearMap.ext fun _ => rfl

/-- Restriction keeps the parameter of the second factor. -/
theorem res_productEps' {U V : ChartSet a × ChartSet b} (h : U ≤ V) :
    (deformedPair ha hb c c' d w).res h (productEps' ha hb c c' d w U) =
      productEps' ha hb c c' d w V :=
  (Algebra.TensorProduct.map_tmul _ _ _ _).trans
    (congrArg₂ (· ⊗ₜ[ℂ] ·) (map_one _) (deformedRes_eps hb c' h.2))

/-- It has weight `-d`. -/
theorem productEps'_mem_piece (U : ChartSet a × ChartSet b) :
    productEps' ha hb c c' d w U ∈ (deformedPair ha hb c c' d w).piece U (-d) :=
  one_tmul_mem_piece (X := chartDeformation ha c d w) (eps_mem_piece hb c' d w U.2)

/-- Multiplication by the parameter of the second factor. -/
abbrev productEpsTwist : (deformedPair ha hb c c' d w).twist (-d) ⟶ 𝟭 _ :=
  mulTwist (productEps' ha hb c c' d w) (productEps'_mem_piece ha hb c c' d w)
    (res_productEps' ha hb c c' d w)

/-- **The systems carry it to multiplication by the parameter.** -/
theorem sndSystem_map_mulTwist (M : (deformedPair ha hb c c' d w).Modules)
    (S : Finset (Fin a → Fin 2)) :
    ((deformedSndSystem ha hb c c' d w).map ((productEpsTwist ha hb c c' d w).app M)).app S =
      ((twistSndSystemIso (-d) chartPos fun hS h => chartPos_mono hS h).hom.app M).app S ≫
        (deformedThickening hb c' d w).ε.app
          (((deformedSndSystem ha hb c c' d w).obj M).obj S) :=
  ObjectProperty.hom_ext _ <| NatTrans.ext <| funext fun _ => ModuleCat.hom_ext <|
    LinearMap.ext fun _ => rfl

open scoped Classical in
/-- **A value is flat if on the module the parameter kills only its multiples.** -/
theorem isFlat_sndSystem_obj (M : (deformedPair ha hb c c' d w).Modules)
    (h : ∀ U (z : Tot M U), productEps' ha hb c c' d w U • z = 0 →
      ∃ z', productEps' ha hb c c' d w U • z' = z) (S : Finset (Fin a → Fin 2)) :
    (deformedThickening hb c' d w).IsFlat
      (((deformedSndSystem ha hb c c' d w).obj M).obj S) := by
  refine (isPrincipalThickening_chartDeformation hb c' d w).isFlat_of_exists_eq fun B x hx => ?_
  have key (hS : PLift S.Nonempty) :=
    exists_map_globalMulHom_eq (productEps' ha hb c c' d w) (productEps'_mem_piece ha hb c c' d w) h
      (siteAt (chartDeformation ha c d w) (chartDeformation hb c' d w) (chartPos S) B) (x hS)
      (congrFun hx hS)
  choose y hy using key
  exact ⟨y, funext hy⟩

end CautisKamnitzer

end
