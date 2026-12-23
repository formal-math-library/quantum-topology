import Canon.Bridge.Proofs.DerivedGeometry.SupportConditions.LevelTwistMaps
import Canon.Bridge.Proofs.DerivedGeometry.SupportConditions.LevelUnitScalars
import Canon.Bridge.Proofs.DerivedGeometry.SupportConditions.TwistSetting
import Canon.Bridge.Proofs.DerivedGeometry.SupportConditions.TwistSystems
import Canon.Bridge.Proofs.DerivedGeometry.SupportConditions.TwistedLevels
import Canon.Lemmas.DerivedGeometry.SupportConditions.GlobalObjects.AmbientInputs
import Canon.Lemmas.DerivedGeometry.SupportConditions.GlobalObjects.CoherentSystem
import Canon.Lemmas.DerivedGeometry.SupportConditions.GlobalObjects.InitialLevels

/-!
# Orthogonality at the first level from twists by the ambient functions

Let an affine smooth point of `Y` be initial over a smooth point of `U` with smooth algebra.  The
functions on the levels of the latter, pushed forward from the point, are exhausted by coherent
systems, whose sheaves on `Y` are perfect.  Twisting a supported coherent sheaf by their duals
shows that a section receiving nothing from the supported coherent sheaves is orthogonal to the
value of each of them at the first level.

See more: Arinkin–Gaitsgory, *Singular support of coherent sheaves and geometric Langlands
conjecture*, Lemma 9.2.6 and Corollary 9.2.7.

## Main results

* `LanglandsSpectral.isOrthogonalModule_of_initial_level`: the orthogonality.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat
open InfinityCat.Operators
open InfinityCat.SegalFibration (mapHo)
open InfinityCat.DerivedRectification (nerveMapOfSmallHom)
open InfinityCat.FreeSections
open SSet.Truncated (HomotopyCategory)
open DerivedGeometry DerivedGeometry.Prestack DerivedGeometry.tuplePower
open DerivedGeometry.SupportConditions (IsAdmissible StrictLevels levelNerve levelObjIso levelSet
  levelSetHom levelScalar levelSystems exists_ambientInputs)
open DerivedGeometry.SupportConditions.NerveModule (eval transition)

attribute [local instance] uliftCategory

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [Field k] [CharZero k]

omit [CharZero k] in
/-- The identification of the algebra at the vertices of a semisimplex is inverse to the action
through the nerve. -/
theorem levelScalar_hom_apply (r : SmallIndex.{u} ⥤ CommAlgCat.{u} k) (d : InjectiveIndex.{u})
    (c : (levelNerve (AsSmall.up ⋙ r)).obj (levelSet d).1) :
    levelScalar r d ((levelObjIso (AsSmall.up ⋙ r) (levelSet d).1 (levelSet d).2).hom.hom c) =
      c :=
  (DerivedGeometry.SupportConditions.levelNerveIso (AsSmall.up ⋙ r)
    (levelSet d)).hom_inv_id_apply c

set_option maxHeartbeats 1000000 in -- the assembly of the twists over the pulled back family
/-- **Orthogonality at the first level.** -/
theorem isOrthogonalModule_of_initial_level {Y U : Prestack k} [Quasicategory U.points]
    (hA : IsQuasiSmoothStack Y) {N : SupportCondition Y} (hN : IsConicalSupportCondition Y N)
    (P : Y ⟶ U) {Φ' : nerve (ULiftHom.{u + 1} (CommAlgCat.{u} k)) ⊗ Δ[1] ⟶ animatedAlgebras k}
    {C : CommAlgCat.{u} k} {w : U.points _⦋0⦌} (S₀ : StrictLevels Φ' U C w)
    (hw : IsSmoothPoint U w) (hC : Algebra.Smooth k C) {y : Y.points _⦋0⦌}
    (bd : Edge w ((Hom.points P).app _ y))
    (hbd : IsStronglyInitial (underObjects.ofEdge (G := Hom.points P) bd))
    (L : (nerve SmallIndex.{u} : SSet.{u + 1}) ⟶ Y.points)
    (j : (nerve InjectiveIndex.{u} : SSet.{u + 1}) ⟶ (smoothPoints Y : SSet.{u + 1}))
    {R : FintypeCat.{0} ⥤ CommRingCat.{u}} [Quasicategory Y.points]
    (hL₁ : L.app (op ⦋0⦌) onePoint = y) (hLd : IsLevelDiagram L)
    (hj : AreNaturallyEquivalent (nerveMap (wideSubcategoryInclusion injectiveMaps.{u}) ≫ L)
      (j ≫ (smoothPoints Y).ι ≫ dgPoints.point Y))
    (ρ : ∀ (S : FintypeCat.{0}) [Nonempty S],
      R.obj S ≃+* CommDGAlgCat.zeroHomology (levelAlgebra j (pointIndex S)).1)
    (hρ : ∀ {S T : FintypeCat.{0}} [Nonempty S] [Nonempty T] (g : S ⟶ T)
      (hg : Function.Injective g)
      (φ : (levelAlgebra j (pointIndex S)).1 ⟶ (levelAlgebra j (pointIndex T)).1),
      (algebraEdge φ).edge =
          (smoothPoints.algebra Y).app _ (j.app _ (nerve.edgeMk (pointIndexHom g hg)).edge) →
        ∀ c, ρ T (R.map g c) = CommDGAlgCat.zeroHomologyMap φ (ρ S c))
    (hdesc : MarkedPair.Descends (moduleFamilyProj k)
      (MarkedPair.baseAt (dgPoints.algebra Y ▷ NFin.{u + 1}) (NFin.pt.{u + 1} 1))
      (j ≫ (smoothPoints Y).ι))
    {Z : SSet.{u + 1}} {q : Z ⟶ (smoothPoints Y : SSet.{u + 1})}
    {i : (supportedModules Y N : SSet.{u + 1}) ⟶ Z}
    (hi : IsFibrewiseIndCompletion.{u} (supportedModulesProj Y N) q i)
    [InnerFibration q] [Quasicategory (smoothPoints Y : SSet.{u + 1})]
    [Quasicategory (coCartesianSections q (fst (smoothPoints Y : SSet.{u + 1}) Δ[0]) :
      SSet.{u + 1})]
    [Quasicategory (supportedCoherent Y N : SSet.{u + 1})]
    {Θ : (supportedCoherent Y N : SSet.{u + 1}) ⟶
      (coCartesianSections q (fst (smoothPoints Y : SSet.{u + 1}) Δ[0]) : SSet.{u + 1})}
    (hΘ : Θ ≫ (coCartesianSections q (fst (smoothPoints Y : SSet.{u + 1}) Δ[0])).ι ≫ fst _ _ =
      MonoidalClosed.curry (supportedRestriction Y N ≫ i))
    (hres : ∀ [Quasicategory (coCartesianSections q ((semiLevels.{u} ≫ j) ▷ Δ[0] ≫
        fst (smoothPoints Y : SSet.{u + 1}) Δ[0]) : SSet.{u + 1})],
      Quasicategory.IsFullyFaithful
        (coCartesianSectionsRestrict q (fst (smoothPoints Y : SSet.{u + 1}) Δ[0])
          (semiLevels.{u} ≫ j)))
    {F : (coCartesianSections q (fst (smoothPoints Y : SSet.{u + 1}) Δ[0]) : SSet.{u + 1}) _⦋0⦌}
    (hF : ∀ a, Subsingleton (hoObj (Θ.app (op ⦋0⦌) a) ⟶ hoObj F))
    {G : (QCoh Y : SSet.{u + 1}) _⦋0⦌} (hG : G ∈ (supportedCoherent Y N).obj (op ⦋0⦌))
    (x₀ : (InfinityCat.fibre q
        (j.app (op ⦋0⦌) (nerveEquiv.symm (pointIndex (FintypeCat.ofSimplex.obj ⦋0⦌)))) :
      SSet.{u + 1}) _⦋0⦌)
    (hx₀ : x₀.1 = (coCartesianSectionsEval q (fst (smoothPoints Y : SSet.{u + 1}) Δ[0])
      (j.app (op ⦋0⦌) (nerveEquiv.symm (pointIndex (FintypeCat.ofSimplex.obj ⦋0⦌))))).app _ F)
    (M : SemifreeModule (algebraOf ((smoothPoints.algebra Y).app _
      (j.app (op ⦋0⦌) (nerveEquiv.symm (pointIndex (FintypeCat.ofSimplex.obj ⦋0⦌)))))).1.obj)
    (hM : sectionValue Y G
        (j.app (op ⦋0⦌) (nerveEquiv.symm (pointIndex (FintypeCat.ofSimplex.obj ⦋0⦌)))).1 =
      tupleVertex (oneTuple _ M)) :
    IsOrthogonalModule hi
      (j.app (op ⦋0⦌) (nerveEquiv.symm (pointIndex (FintypeCat.ofSimplex.obj ⦋0⦌)))) x₀ M := by
  let : Algebra ℚ k := DivisionRing.toRatAlgebra
  have hT := isEquivalence_toAnimated k
  have := quasicategory_dgAlgebra k
  have hq := isCoCartesianFamily_moduleFamilyProj k
  have hnoeth := fun y => (noetherian_isCoherent_smoothPoints hA y).1
  -- the ambient levels
  subst hL₁
  obtain ⟨v₀, hv₀, hv₀x, hv₀e⟩ := underObjects.exists_isStronglyInitial_pointFibreProduct hbd
  let e : Edge (S₀.L.app (op ⦋0⦌) onePoint)
      ((L ≫ Hom.points P).app (op ⦋0⦌) onePoint) := bd.ofEq S₀.L_one.symm rfl
  obtain ⟨hex, huniq⟩ := pointFibreProduct.universal_of_eq (Hom.points P) S₀.L_one hv₀ hv₀x e
    hv₀e.symm
  obtain ⟨r, d₀, hU, hsm, Fm, π, hπ, hflat, H, h₀, h₁, τ, hτ, hτH⟩ :=
    exists_ambientInputs hT P S₀ hw hC hLd e hex huniq j hj ρ hρ
  -- the coherent systems and their sheaves
  have := hU.isNoetherianRing
  obtain ⟨ι, _, _, _, V, p, hVc, hfp, hp, hpθ, hpt, hinj, hunion⟩ :=
    SupportConditions.NerveModule.exists_coherent_exhaustion_functions hU.nerve
  obtain ⟨Gm, D, Φ, hGm, hG₀, hGc, hΦ, hΦ₀, hΦ₁, hΦi, hperf⟩ :=
    exists_twistSystems hq (j ≫ (smoothPoints Y).ι) hdesc hsm π hπ hflat H h₀ h₁ V hVc hfp
  let : Category.{u + 1} (ULift.{u + 1} ι) := Preorder.smallCategory _
  let up : ι ⥤ ULift.{u + 1} ι :=
    (show Monotone (ULift.up : ι → ULift.{u + 1} ι) from fun _ _ h => h).functor
  have := quasicategory_qcoh Y
  let x : (supportedCoherent Y N : SSet.{u + 1}) _⦋0⦌ := ⟨G, hG⟩
  obtain ⟨z, e₀, zmap, hpair, he₀, hzmap, hzid, hzcomp⟩ := exists_supportedTwists hq hnoeth hG
    (up ⋙ nerveHoFunctor D ⋙ underlyingToColours (sheafTensorCategory hq Y)) hperf
  -- the family along the levels
  obtain ⟨_, _, hst, hadd, v, hv, hval, hcoc, hsec⟩ := exists_twistSetting hA hi j hres
  let : ∀ d, Preadditive ((truncation 2).obj (InfinityCat.fibre q
      (j.app _ (nerveEquiv.symm d)) : SSet.{u + 1})).HomotopyCategory :=
    fun _ => indFibrePreadditive hnoeth hi _
  let : ∀ b : ULift.{u + 1} SemiSimplexCategory, Preadditive ((truncation 2).obj
      (InfinityCat.fibre (Limits.pullback.snd q (semiLevels.{u} ≫ j)) (nerveEquiv.symm b) :
        SSet.{u + 1})).HomotopyCategory :=
    fun b => hoPreadditive (hst b)
  let g := nerveMapOfSmallHom.{u + 1, u + 1} semiIndex.{u} ≫
    (j ≫ (smoothPoints Y).ι) ≫ dgPoints.algebra Y
  have hstg : ∀ b : ULift.{u + 1} SemiSimplexCategory, IsStableCategory
      (InfinityCat.fibre (levelProj g) (nerveEquiv.symm b) : SSet.{u + 1}) := fun b =>
    isStableCategory_of_iso
      (fibreIsoOfIsPullback (isPullback_toCylinderEnd_fst (endBase_cylinderBase semiIndex.{u} h₁))
        (nerveEquiv.symm b)).symm
      (isStableCategory_moduleOne (fun R => isStableCategory_moduleCategory R) _)
  let : ∀ b : ULift.{u + 1} SemiSimplexCategory, Preadditive ((truncation 2).obj
      (InfinityCat.fibre (levelProj g) (nerveEquiv.symm b) : SSet.{u + 1})).HomotopyCategory :=
    fun b => hoPreadditive (hstg b)
  have : ∀ b : ULift.{u + 1} SemiSimplexCategory, Limits.HasBinaryBiproducts ((truncation 2).obj
      (InfinityCat.fibre (levelProj g) (nerveEquiv.symm b) : SSet.{u + 1})).HomotopyCategory :=
    fun b =>
      have := (hstg b).quasicategory
      let : Preadditive (SSet.hoFunctor.obj
          (InfinityCat.fibre (levelProj g) (nerveEquiv.symm b) : SSet.{u + 1})) :=
        hoPreadditive (hstg b)
      hasBinaryBiproducts_hoFunctor (hstg b)
  -- points, forms and scalars
  obtain ⟨e₁, he₁c, he₁⟩ := exists_unit_comparison π h₀ hπ hGm hG₀ hGc
  obtain ⟨σu, uu, φu, -, huσ, huM, huθ, huφ, husum, hσcyl⟩ :=
    exists_points_forms_levels π h₀ h₁ hGm hG₀ hGc hΦ hΦ₁ hΦi semiIndex.{u} e₁ he₁
  let S : ULift.{u + 1} SemiSimplexCategory → FintypeCat.{0} := fun b =>
    (levelSet (semiIndex.{u}.obj b)).1
  have : ∀ b, Nonempty (S b) := fun b => (levelSet (semiIndex.{u}.obj b)).2
  let r' := wideSubcategoryInclusion injectiveMaps.{u} ⋙ r
  let t : ∀ b, r'.obj (semiIndex.{u}.obj b) →
      CommDGAlgCat.zeroHomology (levelAlgebra j (semiIndex.{u}.obj b)).1 := fun b c =>
    ρ (S b) (τ (S b) (levelScalar r (semiIndex.{u}.obj b) c))
  have hσf : ∀ b, ∃ hO : (mapHo (moduleToFibre
        (levelBase_app_eq (j := j) semiLevels_app_vertex b))).obj
          (SSet.hoObj (unitObject (levelAlgebra j (semiIndex.{u}.obj b)))) =
        HomotopyCategory.mk (V := (truncation 2).obj
          (InfinityCat.fibre (levelProj g) (nerveEquiv.symm b) : SSet.{u + 1})) (unitFibre g b),
      ∀ c, σu b c = eqToHom hO.symm ≫
        (mapHo (moduleToFibre (levelBase_app_eq (j := j) semiLevels_app_vertex b))).map
          (scalarEnd (t b c) (SSet.hoObj (unitObject (levelAlgebra j (semiIndex.{u}.obj b))))) ≫
          eqToHom hO := by
    rintro ⟨⟨n⟩⟩
    obtain ⟨hO, h⟩ := exists_levelUnitScalars j ρ π hπ h₀ h₁ τ hτH hGm hG₀ e₁ he₁c
      (fun b c => σu b c) hσcyl n
    exact ⟨hO, fun c => h c _
      ((SupportConditions.levelNerveIso (AsSmall.up ⋙ r)
        (levelSet (semiIndex.{u}.obj ⟨⟨n⟩⟩))).inv_hom_id_apply c).symm⟩
  let W := levelSystems
    ((show Monotone (ULift.down : ULift.{u + 1} ι → ι) from fun _ _ h => h).functor ⋙ V)
    fun a => hVc a.down
  have hcart : ∀ w' : (supportedCoherent Y N : SSet.{u + 1}) _⦋0⦌,
      ∀ {c d : ULift.{u + 1} SemiSimplexCategory} (θ : c ⟶ d),
      (indexFunctor (Limits.pullback.snd q (semiLevels.{u} ≫ j))).IsStronglyCocartesian θ
        (((valueArrows (Limits.pullback.snd q (semiLevels.{u} ≫ j)) Set.univ).arrow θ).app
          (HomotopyCategory.mk (v.app _ (Θ.app _ w')))) := fun w' _ _ θ =>
    isStronglyCocartesian_valueArrows _ Set.univ
      (fun {_ _} θ => hcoc (Θ.app _ w') (nerve.edgeMk θ).edge) θ
  have : InnerFibration (Limits.pullback.snd q
      (nerveMapOfSmallHom.{u + 1, u + 1} semiIndex.{u} ≫ j)) :=
    (inferInstance : InnerFibration (Limits.pullback.snd q (semiLevels.{u} ≫ j)))
  let : ∀ b : ULift.{u + 1} SemiSimplexCategory, Preadditive ((truncation 2).obj
      (InfinityCat.fibre (Limits.pullback.snd q
        (nerveMapOfSmallHom.{u + 1, u + 1} semiIndex.{u} ≫ j)) (nerveEquiv.symm b) :
          SSet.{u + 1})).HomotopyCategory :=
    fun b => hoPreadditive (hst b)
  obtain ⟨σ', κ', φ', hσ', hκσ, hκT, hκθ, hφκ, hφsum⟩ :=
    exists_levelTwistMaps hq j semiIndex.{u} hi.2.2.2.1.choose hi.2.2.2.1.choose_spec
      semiLevels_app_vertex hadd hΘ hval hsec hcart hΦ hΦ₀ up x z hpair e₀ he₀ zmap hzmap t
      (fun b c => σu b c) hσf
      (V := fun a b => ULift.{u + 1} ((W.obj (up.obj a)).obj (semiIndex.{u}.obj b)))
      (F := fun a b => ULift.{u + 1} ((W.obj (up.obj a)).obj (semiIndex.{u}.obj b) →ₗ[
        r'.obj (semiIndex.{u}.obj b)] r'.obj (semiIndex.{u}.obj b)))
      (fun a b c m => ⟨c • m.down⟩) (fun a b f m => f.down m.down)
      (fun {a a'} h b m =>
        ⟨((W.map (up.map (homOfLE h))).app (semiIndex.{u}.obj b)).hom m.down⟩)
      (fun a {b b'} θ m => ⟨(W.obj (up.obj a)).map (semiIndex.{u}.map θ) m.down⟩)
      (fun a b => AddMonoidHom.mk' (fun m => uu (up.obj a) b m.down) fun m m' => map_add _ _ _)
      (fun a b f => φu (up.obj a) b f.down) (fun a b c m => huσ _ b c m.down)
      (fun {a a'} h b m => huM (up.map (homOfLE h)) b m.down)
      (fun a {b b'} θ m => huθ _ θ m.down) (fun a b f m => huφ _ b f.down m.down)
  -- linear over the nerve
  let lev : ℕ → ULift.{u + 1} SemiSimplexCategory := fun n => ULift.up ⦋n⦌ₛ
  let into : ∀ n, (levelNerve (AsSmall.up ⋙ r)).obj (S (lev n)) →+*
      r'.obj (semiIndex.{u}.obj (lev n)) := fun n =>
    (SupportConditions.levelNerveIso (AsSmall.up ⋙ r)
      (levelSet (semiIndex.{u}.obj (lev n)))).hom.hom
  have hinto : ∀ n c, levelScalar r (semiIndex.{u}.obj (lev n)) (into n c) = c := fun n c =>
    levelScalar_hom_apply r _ c
  have hsmul : ∀ a n (c : (levelNerve (AsSmall.up ⋙ r)).obj (S (lev n)))
      (m : (eval _ (S (lev n))).obj (V.obj a)),
      (into n c • (show (W.obj (up.obj a)).obj (semiIndex.{u}.obj (lev n)) from m) :
        (W.obj (up.obj a)).obj (semiIndex.{u}.obj (lev n))) =
      (show (W.obj (up.obj a)).obj (semiIndex.{u}.obj (lev n)) from c • m) := fun a n c m =>
    congrArg (fun e : (levelNerve (AsSmall.up ⋙ r)).obj (S (lev n)) => e • m) (hinto n c)
  let form : ∀ a n, ((eval _ (S (lev n))).obj (V.obj a) →ₗ[
        (levelNerve (AsSmall.up ⋙ r)).obj (S (lev n))]
        (levelNerve (AsSmall.up ⋙ r)).obj (S (lev n))) →
      ((W.obj (up.obj a)).obj (semiIndex.{u}.obj (lev n)) →ₗ[
        r'.obj (semiIndex.{u}.obj (lev n))] r'.obj (semiIndex.{u}.obj (lev n))) := fun a n f =>
    { toFun := fun m => into n (f m)
      map_add' := fun m m' => (congrArg (into n) (map_add f _ _)).trans (map_add _ _ _)
      map_smul' := fun c m => by
        obtain ⟨c, rfl⟩ : ∃ c', into n c' = c := ⟨levelScalar r _ c,
          (SupportConditions.levelNerveIso (AsSmall.up ⋙ r)
            (levelSet (semiIndex.{u}.obj (lev n)))).inv_hom_id_apply c⟩
        exact (congrArg (fun e => into n (f e)) (hsmul a n c m)).trans
          ((congrArg (into n) (map_smul f c _)).trans (map_mul (into n) _ _)) }
  let x' := Θ.app (op ⦋0⦌) x
  refine isOrthogonalModule_of_twisted_values hA hN hi j hadd hΘ hv hval hcoc hsec ρ hρ hU τ hτ V
    hfp p hp hpθ hpt hinj hunion x z zmap hzid hzcomp
    (fun n c => σ' (lev n) (into n c)) (fun n M' hM' c c' => ?_)
    (fun a n => AddMonoidHom.mk' (fun m => κ' a (lev n) ⟨m⟩)
      fun m m' => map_add (κ' a (lev n)) ⟨m⟩ ⟨m'⟩)
    (fun a n c m => (congrArg (fun e => κ' a (lev n) ⟨e⟩) (hsmul a n c m).symm).trans
      (hκσ a (lev n) (into n c) ⟨m⟩))
    (fun {a a'} h n m => hκT h (lev n) ⟨m⟩) (fun a n l m => ?_)
    (fun a n f => φ' a (lev n) ⟨form a n f⟩) (fun a n f m => hφκ a (lev n) ⟨form a n f⟩ ⟨m⟩)
    (fun {a a'} h n m f g' hfg => hφsum h (lev n) (fun l => ⟨form a n (f l)⟩) (fun l => ⟨g' l⟩)
      (husum (up.map (homOfLE h)) (lev n) (fun l => form a n (f l)) (fun l => g' l) fun e => ?_))
    F hF _ (congrArg (j.app _) (semiLevels_app_vertex _)) x₀ hx₀ M hM
  · let I := (mapHo (levelFibreIso (q := q) (j := j) semiLevels_app_vertex (lev n)).hom)
    have hb := congrArg hoObj (levelFibreIso_value semiLevels_app_vertex
      (comp_homVertexEquiv_symm_comp_eq j (Θ.app _ x))
      ((hsec (Θ.app _ x)).trans (Category.assoc _ _ _)) (lev n))
    refine (congrArg (fun e => eqToHom hb.symm ≫ e ≫ eqToHom hb)
      (hσ' (lev n) (into n c') M' hM' (eqToIso hb ≪≫ c))).trans ?_
    have ht : t (lev n) (into n c') = ρ (S (lev n)) (τ (S (lev n)) c') :=
      congrArg (fun e => ρ (S (lev n)) (τ (S (lev n)) e)) (hinto n c')
    rw [ht]
    exact conj_eqToIso_trans hb.symm hb hb c _
  · refine (hκθ a ((ULift.upFunctor : SemiSimplexCategory ⥤ _).map
      (SemiSimplexCategory.semiFace l)) ⟨m⟩).trans ?_
    refine congrArg (fun e => κ' a (lev (n + 1)) ⟨e⟩) ?_
    exact congrArg (fun f : S (lev n) ⟶ S (lev (n + 1)) => transition (V.obj a) f m)
      (congrArg FintypeCat.ofSimplex.map (SemiSimplexCategory.simplexHom_semiFace l))
  · refine (hfg e).trans (Finset.sum_congr rfl fun l _ => ?_)
    exact (hsmul a' n (f l e) (g' l)).symm

end LanglandsSpectral

end
