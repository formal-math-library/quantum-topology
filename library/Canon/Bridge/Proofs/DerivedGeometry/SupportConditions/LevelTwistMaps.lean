import Canon.Bridge.Proofs.DerivedGeometry.SupportConditions.LevelColours
import Canon.Bridge.Proofs.DerivedGeometry.SupportConditions.LevelMember
import Canon.Bridge.Proofs.DerivedGeometry.SupportConditions.TwistSources
import Canon.Lemmas.InfinityCat.FamilyTensor.ImageValues
import Canon.Lemmas.InfinityCat.FamilyTensor.PointColours
import Canon.Lemmas.InfinityCat.FamilyTensor.TwistedImages

/-!
# The maps between values of twists along the levels

Along a diagram of levels let the values of a family of sheaves have scalars, points and forms.
Twists of a supported coherent sheaf by the sheaves of the family then have maps between the
values of their restrictions at the points and the forms, linear in the scalars, which act through
homology in degree zero, and compatible along the twists and under transport.

See more: Arinkin–Gaitsgory, *Singular support of coherent sheaves and geometric Langlands
conjecture*, Proposition 9.2.6.

## Main results

* `DerivedGeometry.Prestack.exists_levelTwistMaps`
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat
open InfinityCat.Operators InfinityCat.SymmetricMonoidalInfinityCategory
open InfinityCat.DerivedRectification (nerveMapOfSmallHom)
open InfinityCat.SegalFibration (mapHo mapHo_comp)
open InfinityCat.FreeSections
open SSet.Truncated (HomotopyCategory)
open DerivedGeometry.PerfectStacks (rightAct)

noncomputable section

namespace DerivedGeometry.Prestack

/-- A conjugate of a conjugate. -/
theorem exists_conj_trans {C : Type*} [Category C] {a a' b b' c c' : C} {f : a ⟶ a'} {g : b ⟶ b'}
    {l : c ⟶ c'} {p : a = b} {p' : b' = a'} {r : b = c} {r' : c' = b'}
    (hf : f = eqToHom p ≫ g ≫ eqToHom p') (hg : g = eqToHom r ≫ l ≫ eqToHom r') :
    ∃ w w', f = eqToHom w ≫ l ≫ eqToHom w' := by
  subst hf hg p p' r r'
  exact ⟨rfl, rfl, by simp⟩

/-- Conjugating by an equality and then undoing it. -/
theorem conj_eqToIso_trans {C : Type*} [Category C] {a a' c : C} (p : a = a') (p' : a' = a)
    (r : a' = a) (b : a ≅ c) (f : c ⟶ c) :
    eqToHom p ≫ ((eqToIso r ≪≫ b).hom ≫ f ≫ (eqToIso r ≪≫ b).inv) ≫ eqToHom p' =
      b.hom ≫ f ≫ b.inv := by
  subst p
  simp

attribute [local instance] DivisionRing.toRatAlgebra

variable {k : Type u} [Field k] [CharZero k] {Y : Prestack k} {N : SupportCondition Y}
  [Quasicategory (DGAlgebra k)] (hq : IsCoCartesianFamily (moduleFamilyProj k))
  {J : Type (u + 1)} [SmallCategory J] (j : nerve J ⟶ (smoothPoints Y : SSet.{u + 1}))
  {B : Type (u + 1)} [Category.{0} B] (e : B ⥤ J)
  {Z : SSet.{u + 1}} {q : Z ⟶ (smoothPoints Y : SSet.{u + 1})}
  {i : (supportedModules Y N : SSet.{u + 1}) ⟶ Z} (hi : i ≫ q = supportedModulesProj Y N)
  (hind : ∀ s, IsIndCompletion.{u} (fibreMap i hi s))
  (hφ₀ : ∀ b, (nerveMapOfSmallHom.{u + 1, u + 1} e).app (op ⦋0⦌) (nerveEquiv.symm b) =
    nerveEquiv.symm (e.obj b))
  [InnerFibration (Limits.pullback.snd q (nerveMapOfSmallHom.{u + 1, u + 1} e ≫ j))]
  [∀ b, Preadditive ((truncation 2).obj (InfinityCat.fibre
    (Limits.pullback.snd q (nerveMapOfSmallHom.{u + 1, u + 1} e ≫ j)) (nerveEquiv.symm b) :
      SSet.{u + 1})).HomotopyCategory]
  [∀ b, Preadditive ((truncation 2).obj (InfinityCat.fibre q
    (j.app (op ⦋0⦌) (nerveEquiv.symm (e.obj b))) : SSet.{u + 1})).HomotopyCategory]
  (hJ : ∀ b, (mapHo (levelFibreIso (q := q) (j := j) hφ₀ b).hom).Additive)
  [∀ b, Preadditive ((truncation 2).obj (InfinityCat.fibre
    (levelProj (nerveMapOfSmallHom.{u + 1, u + 1} e ≫
      (j ≫ (smoothPoints Y).ι) ≫ dgPoints.algebra Y)) (nerveEquiv.symm b) :
      SSet.{u + 1})).HomotopyCategory]
  [∀ b, Limits.HasBinaryBiproducts ((truncation 2).obj (InfinityCat.fibre
    (levelProj (nerveMapOfSmallHom.{u + 1, u + 1} e ≫
      (j ≫ (smoothPoints Y).ι) ≫ dgPoints.algebra Y)) (nerveEquiv.symm b) :
      SSet.{u + 1})).HomotopyCategory]
  {Θ : (supportedCoherent Y N : SSet.{u + 1}) ⟶
    (coCartesianSections q (fst (smoothPoints Y : SSet.{u + 1}) Δ[0]) : SSet.{u + 1})}
  (hΘ : Θ ≫ (coCartesianSections q (fst (smoothPoints Y : SSet.{u + 1}) Δ[0])).ι ≫ fst _ _ =
    MonoidalClosed.curry (supportedRestriction Y N ≫ i))
  {v : (coCartesianSections q (fst (smoothPoints Y : SSet.{u + 1}) Δ[0]) : SSet.{u + 1}) ⟶
    sectionsIn (Limits.pullback.snd q (nerveMapOfSmallHom.{u + 1, u + 1} e ≫ j)) Set.univ}
  (hval : ∀ b, v ≫
      value (Limits.pullback.snd q (nerveMapOfSmallHom.{u + 1, u + 1} e ≫ j)) Set.univ b ≫
      (fibreIsoOfIsPullback (IsPullback.of_hasPullback q
        (nerveMapOfSmallHom.{u + 1, u + 1} e ≫ j)) (nerveEquiv.symm b)).hom ≫
        (InfinityCat.fibre q ((nerveMapOfSmallHom.{u + 1, u + 1} e ≫ j).app _
          (nerveEquiv.symm b))).ι =
    coCartesianSectionsEval q (fst (smoothPoints Y : SSet.{u + 1}) Δ[0])
      ((nerveMapOfSmallHom.{u + 1, u + 1} e ≫ j).app _ (nerveEquiv.symm b)))
  (hsec : ∀ w, (homVertexEquiv _ (Limits.pullback q
      (nerveMapOfSmallHom.{u + 1, u + 1} e ≫ j))).symm (v.app _ w).1 ≫
        Limits.pullback.fst q (nerveMapOfSmallHom.{u + 1, u + 1} e ≫ j) =
    (nerveMapOfSmallHom.{u + 1, u + 1} e ≫ j) ≫
      (homVertexEquiv (smoothPoints Y : SSet.{u + 1}) Z).symm w.1.1)
  (hcart : ∀ w : (supportedCoherent Y N : SSet.{u + 1}) _⦋0⦌, ∀ {c d : B} (θ : c ⟶ d),
    (indexFunctor (Limits.pullback.snd q (nerveMapOfSmallHom.{u + 1, u + 1} e ≫ j))
      ).IsStronglyCocartesian θ (((valueArrows
        (Limits.pullback.snd q (nerveMapOfSmallHom.{u + 1, u + 1} e ≫ j)) Set.univ).arrow θ).app
          (HomotopyCategory.mk (v.app _ (Θ.app _ w)))))
  {κ₀ : Type (u + 1)} [SmallCategory κ₀] {D : nerve κ₀ ⟶ (QCoh Y : SSet.{u + 1})}
  {Φ : nerve J ⊗ (nerve κ₀ ⊗ Δ[1]) ⟶ moduleFamily k}
  (hΦ : Φ ≫ moduleFamilyProj k = fst _ _ ≫
    lift ((j ≫ (smoothPoints Y).ι) ≫ dgPoints.algebra Y) (SSet.const (NFin.pt.{u + 1} 1)))
  (hΦ₀ : nerve J ◁ ι₀ ≫ Φ = (j ≫ (smoothPoints Y).ι) ▷ nerve κ₀ ≫
    (dgPoints Y : SSet.{u + 1}) ◁ D ≫
      MarkedPair.sectionFamily (moduleFamilyProj k) (dgPoints.algebra Y ▷ NFin.{u + 1})
        (NFin.pt.{u + 1} 1))

set_option maxHeartbeats 600000 in -- the long types of values and colours
include hind hJ hΘ hval hsec hΦ₀ in
/-- **The maps between the values of twists at points and forms.** -/
theorem exists_levelTwistMaps {ι : Type*} [Preorder ι] (S : ι ⥤ κ₀)
    (x : (supportedCoherent Y N : SSet.{u + 1}) _⦋0⦌)
    (z : ι → (supportedCoherent Y N : SSet.{u + 1}) _⦋0⦌)
    (hpair : ∀ a, ∃ M, Nonempty (ExactPairing
      (colourAt (sheafTensorCategory hq Y) (D.app (op ⦋0⦌) (nerveEquiv.symm (S.obj a)))) M))
    (e₀ : ∀ a, colourAt (sheafTensorCategory hq Y) (z a).1 ⊗
        colourAt (sheafTensorCategory hq Y) (D.app (op ⦋0⦌) (nerveEquiv.symm (S.obj a))) ⟶
      colourAt (sheafTensorCategory hq Y) x.1)
    (he₀ : ∀ a, IsTransposeUniversal (e₀ a))
    (zmap : ∀ {a b : ι}, a ≤ b →
      (HomotopyCategory.mk (V := (truncation 2).obj (supportedCoherent Y N : SSet.{u + 1})) (z b) ⟶
        HomotopyCategory.mk (z a)))
    (hzmap : ∀ {a b} (h : a ≤ b),
      (underlyingToColours (sheafTensorCategory hq Y)).map
          ((mapHo (supportedCoherent Y N).ι).map (zmap h)) ▷
            colourAt (sheafTensorCategory hq Y) (D.app (op ⦋0⦌) (nerveEquiv.symm (S.obj a))) ≫ e₀ a =
        colourAt (sheafTensorCategory hq Y) (z b).1 ◁ (underlyingToColours
            (sheafTensorCategory hq Y)).map ((nerveHoFunctor D).map (S.map (homOfLE h))) ≫ e₀ b)
    {Λ : B → Type u} (t : ∀ c, Λ c → CommDGAlgCat.zeroHomology (levelAlgebra j (e.obj c)).1) :
    let g := nerveMapOfSmallHom.{u + 1, u + 1} e ≫ (j ≫ (smoothPoints Y).ι) ≫ dgPoints.algebra Y
    let O := fun c : B => HomotopyCategory.mk (V := (truncation 2).obj
      (InfinityCat.fibre (levelProj g) (nerveEquiv.symm c) : SSet.{u + 1})) (unitFibre g c)
    let M := fun (a : ι) (c : B) => (nerveHoFunctor (valuesFibre e hΦ c)).obj (S.obj a)
    let p := Limits.pullback.snd q (nerveMapOfSmallHom.{u + 1, u + 1} e ≫ j)
    let X := fun (w : (supportedCoherent Y N : SSet.{u + 1}) _⦋0⦌) (c : B) =>
      (mapHo (value p Set.univ c)).obj (HomotopyCategory.mk (v.app _ (Θ.app _ w)))
    ∀ (σf : ∀ c, Λ c → End (O c)),
    (∀ c, ∃ hO : (mapHo (moduleToFibre (levelBase_app_eq (j := j) hφ₀ c))).obj
        (SSet.hoObj (unitObject (levelAlgebra j (e.obj c)))) = O c,
      ∀ l, σf c l = eqToHom hO.symm ≫
        (mapHo (moduleToFibre (levelBase_app_eq (j := j) hφ₀ c))).map
          (scalarEnd (t c l) (SSet.hoObj (unitObject (levelAlgebra j (e.obj c))))) ≫ eqToHom hO) →
    ∀ {V F : ι → B → Type (u + 1)} [∀ a c, AddCommGroup (V a c)]
      (smul : ∀ a c, Λ c → V a c → V a c) (app : ∀ a c, F a c → V a c → Λ c)
      (tr : ∀ {a b}, a ≤ b → ∀ c, V a c → V b c) (push : ∀ a {c d}, (c ⟶ d) → V a c → V a d)
      (u₀ : ∀ a c, V a c →+ (O c ⟶ M a c)) (φ₀ : ∀ a c, F a c → (M a c ⟶ O c)),
      (∀ a c l m, u₀ a c (smul a c l m) = σf c l ≫ u₀ a c m) →
      (∀ {a b} (h : a ≤ b) c m, u₀ a c m ≫
        (nerveHoFunctor (valuesFibre e hΦ c)).map (S.map (homOfLE h)) = u₀ b c (tr h c m)) →
      (∀ a {c d} (θ : c ⟶ d) m, (fibreι (levelProj g) c).map (u₀ a c m) ≫
          (nerveHoFunctor (valuesOver e hΦ (S.obj a))).map θ =
        (nerveHoFunctor (levelUnitSection g)).map θ ≫
          (fibreι (levelProj g) d).map (u₀ a d (push a θ m))) →
      (∀ a c f m, u₀ a c m ≫ φ₀ a c f = σf c (app a c f m)) →
      ∃ (σ : ∀ c, Λ c → End (X x c)) (κ : ∀ a c, V a c →+ (X (z a) c ⟶ X x c))
        (φ : ∀ a c, F a c → (X x c ⟶ X (z a) c)),
        (∀ c l (M' : SemifreeModule (levelAlgebra j (e.obj c)).1.obj)
          (hM : IsSupportedPair j N (e.obj c) ⟨levelAlgebra j (e.obj c), M'⟩)
          (b : (mapHo (levelFibreIso (q := q) (j := j) hφ₀ c).hom).obj (X x c) ≅
            pairValue hi hM),
          (mapHo (levelFibreIso (q := q) (j := j) hφ₀ c).hom).map (σ c l) =
            b.hom ≫ pairScalars hi hM hind (t c l) ≫ b.inv) ∧
        (∀ a c l m, κ a c (smul a c l m) = κ a c m ≫ σ c l) ∧
        (∀ {a b} (h : a ≤ b) c m, (mapHo (value p Set.univ c)).map
            ((mapHo v).map ((mapHo Θ).map (zmap h))) ≫ κ a c m = κ b c (tr h c m)) ∧
        (∀ a {c d} (θ : c ⟶ d) m, (valueArrows p Set.univ).transportMap (isFibreModel_fibreι p)
          (hcart (z a)) θ (HomotopyCategory.mk (v.app _ (Θ.app _ x))) (κ a c m) =
            κ a d (push a θ m)) ∧
        (∀ a c f m, φ a c f ≫ κ a c m = σ c (app a c f m)) ∧
        ∀ {a b} (h : a ≤ b) c {n : ℕ} (f : Fin n → F a c) (m : Fin n → V b c),
          (nerveHoFunctor (valuesFibre e hΦ c)).map (S.map (homOfLE h)) =
              ∑ l, φ₀ a c (f l) ≫ u₀ b c (m l) →
            (mapHo (value p Set.univ c)).map ((mapHo v).map ((mapHo Θ).map (zmap h))) =
              ∑ l, κ b c (m l) ≫ φ a c (f l) := by
  intro g O M p X σf hσf V F _ smul app tr push u₀ φ₀ huσ huM huθ huφ
  let ψ := nerveMapOfSmallHom.{u + 1, u + 1} e ≫ j
  let : ∀ c, Preadditive ((truncation 2).obj (InfinityCat.fibre (familyOver.proj
      (moduleFamilyProj k) (levelBase ψ) (NFin.pt.{u + 1} 1)) (nerveEquiv.symm c) :
        SSet.{u + 1})).HomotopyCategory :=
    fun c => (inferInstance : Preadditive ((truncation 2).obj (InfinityCat.fibre (levelProj g)
      (nerveEquiv.symm c) : SSet.{u + 1})).HomotopyCategory)
  have : ∀ c, Limits.HasBinaryBiproducts ((truncation 2).obj (InfinityCat.fibre (familyOver.proj
      (moduleFamilyProj k) (levelBase ψ) (NFin.pt.{u + 1} 1)) (nerveEquiv.symm c) :
        SSet.{u + 1})).HomotopyCategory :=
    fun c => (inferInstance : Limits.HasBinaryBiproducts ((truncation 2).obj (InfinityCat.fibre
      (levelProj g) (nerveEquiv.symm c) : SSet.{u + 1})).HomotopyCategory)
  -- the sheaves as sections along the levels
  obtain ⟨ρ, hρs, hfam⟩ := familyOver.exists_pulledSections hq (dgPoints.algebra Y)
    (ψ ≫ (smoothPoints Y).ι)
  have hρ : ρ ≫ (familyOver.sectionsCategory hq (levelBase ψ) (𝟙 (nerve B))).proj = qcohProj Y :=
    hρs.1
  choose r hr using fun c : B => familyOver.exists_isRestriction (hq := hq) (f := levelBase ψ)
    (h := 𝟙 (nerve B)) (h' := SSet.const (nerveEquiv.symm c))
    (a := (SSet.const (nerveEquiv.symm c) : (Δ[0] : SSet.{u + 1}) ⟶ nerve B)) (Category.comp_id _)
  choose P₀ hP₀ using fun c : B => exists_monoidalPreadditive_pointSections (hq := hq)
    (levelBase_app_eq (j := j) hφ₀ c)
  let : ∀ c : B, Preadditive (Colours (isOperatorCategory_homotopyIndex
    (familyOver.pointSections hq (levelBase ψ) (nerveEquiv.symm c)))) := P₀
  have : ∀ c : B, MonoidalPreadditive (Colours (isOperatorCategory_homotopyIndex
    (familyOver.pointSections hq (levelBase ψ) (nerveEquiv.symm c)))) := hP₀
  have : Quasicategory (familyOver (moduleFamilyProj k) (levelBase ψ) (NFin.pt.{u + 1} 1)) :=
    (familyOver.familyQCat hq.1 (levelBase ψ) (NFin.pt.{u + 1} 1)).property
  have : ∀ c : B, (familyOver.colourFibre hq (levelBase ψ) (nerveEquiv.symm c)).Additive :=
    fun c => by
      have : (familyOver.colourFibre hq (levelBase ψ) (nerveEquiv.symm c)).IsEquivalence :=
        familyOver.isEquivalence_colourFibre _
      have : Limits.HasBinaryProducts (Colours (isOperatorCategory_homotopyIndex
          (familyOver.pointSections hq (levelBase ψ) (nerveEquiv.symm c)))) :=
        Adjunction.hasLimitsOfShape_of_equivalence
          (familyOver.colourFibre hq (levelBase ψ) (nerveEquiv.symm c))
      have := Limits.HasBinaryBiproducts.of_hasBinaryProducts (C := Colours
        (isOperatorCategory_homotopyIndex
          (familyOver.pointSections hq (levelBase ψ) (nerveEquiv.symm c))))
      exact Functor.additive_of_isEquivalence _
  let C₀ := sheafTensorCategory hq Y
  let C₁ := familyOver.sectionsCategory hq (levelBase ψ) (𝟙 (nerve B))
  have hρm : IsSymmetricMonoidalFunctor C₀ C₁ ρ := hρs
  let R₁ := colourFunctor (isOperatorCategory_homotopyIndex C₀)
    (isOperatorCategory_homotopyIndex C₁) (ofSymMon hρm)
  -- the unit and the values of the family
  obtain ⟨s, ⟨η₀⟩, hs₀⟩ := exists_levelUnit ψ hρ hfam hρs
  let d := fun a : ι =>
    (InfinityCat.underlyingMap ρ hρ).app _ (D.app (op ⦋0⦌) (nerveEquiv.symm (S.obj a)))
  let Dc : ι ⥤ Colours (isOperatorCategory_homotopyIndex C₁) :=
    S ⋙ nerveHoFunctor D ⋙ underlyingToColours C₀ ⋙ R₁
  have hdm : ∀ {a b : ι} (h : a ≤ b) c, ∃ q₁ q₂,
      (familyOver.colourFibre hq (levelBase ψ) (nerveEquiv.symm c)).map
          ((colourFunctor (isOperatorCategory_homotopyIndex C₁) (isOperatorCategory_homotopyIndex _)
            (ofSymMon (hr c).isSymmetricMonoidalFunctor)).map (Dc.map (homOfLE h))) =
        eqToHom q₁ ≫ (nerveHoFunctor (valuesFibre e hΦ c)).map (S.map (homOfLE h)) ≫
          eqToHom q₂ := fun {a b} h c => by
    obtain ⟨E, hE, hDE⟩ := exists_pulledValues j e hΦ hρ hfam hΦ₀ c
    obtain ⟨o, o', ho⟩ := familyOver.exists_colourFibre_map_eq hr hE
      ((nerveHoFunctor D).map (S.map (homOfLE h)))
    have hR : Dc.map (homOfLE h) = (underlyingToColours C₁).map
        ((mapHo (InfinityCat.underlyingMap ρ hρ)).map
          ((nerveHoFunctor D).map (S.map (homOfLE h)))) :=
      colourFunctor_map_underlyingToColours hρm _
    have hN := Functor.congr_hom ((nerveHoFunctor_comp D E).trans (congrArg nerveHoFunctor hDE))
      (S.map (homOfLE h))
    exact exists_conj_trans ((congrArg (fun n => (familyOver.colourFibre hq (levelBase ψ) _).map
      ((colourFunctor _ _ (ofSymMon (hr c).isSymmetricMonoidalFunctor)).map n)) hR).trans ho) hN
  let D' : ι → (nerve B ⟶ levelFamily g) := fun a => valuesOver e hΦ (S.obj a)
  let D₁ : ι → (nerve B ⟶ familyOver (moduleFamilyProj k) (levelBase ψ) (NFin.pt.{u + 1} 1)) := D'
  have hD₁ : ∀ a, familyOver.sectionMap (moduleFamilyProj k) (levelBase ψ) (NFin.pt 1) (𝟙 _)
      (d a) = D₁ a :=
    fun a => sectionMap_pulled_eq_valuesOver j e hΦ hρ hfam (S.obj a) hΦ₀
  obtain ⟨σ₀, ν, P, Q, hσ₀, hPσ, hPD, hPθ, hPQ, hPsum⟩ := familyOver.exists_pointForms hr η₀
    (d := d) (fun h => Dc.map (homOfLE h)) hs₀
    (D₁ := D₁) hD₁
    (O := fun c => unitFibre g c) (fun c => rfl)
    (N := fun a c => (valuesFibre e hΦ c).app _ (nerveEquiv.symm (S.obj a))) (fun a c => rfl)
    (fun h c => (nerveHoFunctor (valuesFibre e hΦ c)).map (S.map (homOfLE h)))
    σf smul app tr push u₀ φ₀ hdm huσ huM
    (fun a {c c'} θ m => ⟨rfl, rfl, rfl, rfl, (congrArg (_ ≫ ·)
      ((Category.id_comp _).trans (Category.comp_id _))).trans ((huθ a θ m).trans
        (congrArg (· ≫ _) ((Category.id_comp _).trans (Category.comp_id _)).symm))⟩)
    huφ
  -- the twists
  obtain ⟨E, hE, hval', hsec'⟩ := exists_levelPart_values ψ hi hρ hfam hΘ hval hsec
  have hmem := sectionMap_levelSections_mem (N := N) ψ hρ hfam
  let ξ := levelSections (N := N) ψ hρ
  let m : ∀ {a b : ι}, a ≤ b → (colourAt C₁ (ξ.app _ (z b)) ⟶ colourAt C₁ (ξ.app _ (z a))) :=
    fun h => (underlyingToColours C₁).map ((mapHo ξ).map (zmap h))
  let e' := fun a => mapPairing R₁ (e₀ a)
  let e₁ : ∀ a, colourAt C₁ (ξ.app _ (z a)) ⊗ Dc.obj a ⟶ colourAt C₁ (ξ.app _ x) := e'
  have hm : ∀ {a b : ι} (h : a ≤ b), m h ▷ Dc.obj a ≫ e₁ a =
      colourAt C₁ (ξ.app _ (z b)) ◁ Dc.map (homOfLE h) ≫ e₁ b := fun {a b} h => by
    have hR : R₁.map ((underlyingToColours C₀).map
        ((mapHo (supportedCoherent Y N).ι).map (zmap h))) = m h :=
      (colourFunctor_map_underlyingToColours hρm _).trans (congrArg (underlyingToColours C₁).map
        ((Functor.congr_hom (mapHo_comp (supportedCoherent Y N).ι
          (InfinityCat.underlyingMap ρ hρ)) (zmap h)).trans
            ((Category.id_comp _).trans (Category.comp_id _))).symm)
    refine (congrArg (fun n => n ▷ Dc.obj a ≫ e₁ a) hR.symm).trans ?_
    exact map_whiskerRight_mapPairing R₁ (hzmap h)
  -- sums of maps of colours
  have hval_add : ∀ {a b : (sectionsAt (moduleFamilyProj k)
        ((𝟙 (nerve B)) ▷ NFin.{u + 1} ≫ levelBase ψ ▷ NFin.{u + 1}) (NFin.pt 1) :
          SSet.{u + 1}) _⦋0⦌}
      (ha : ∀ y, (familyOver.sectionMap (moduleFamilyProj k) (levelBase ψ) (NFin.pt 1) (𝟙 _)
        a).app _ y ∈ supportedLevelSet N ψ)
      (hb : ∀ y, (familyOver.sectionMap (moduleFamilyProj k) (levelBase ψ) (NFin.pt 1) (𝟙 _)
        b).app _ y ∈ supportedLevelSet N ψ)
      {x y : (sectionsIn p Set.univ : SSet.{u + 1}) _⦋0⦌}
      (hx : (homVertexEquiv (nerve B) _).symm x.1 =
        familyOver.partSection a ha ≫ supportedLevelMap ψ hi)
      (hy : (homVertexEquiv (nerve B) _).symm y.1 =
        familyOver.partSection b hb ≫ supportedLevelMap ψ hi) (c : B) n n',
      familyOver.valueHom hr ha hb (supportedLevelMap_snd ψ hi) hx hy (c := c) (n + n') =
        familyOver.valueHom hr ha hb (supportedLevelMap_snd ψ hi) hx hy n +
          familyOver.valueHom hr ha hb (supportedLevelMap_snd ψ hi) hx hy n' :=
    fun ha hb _ _ hx hy c n n' => by
      let I := mapHo (levelFibreIso (q := q) (j := j) hφ₀ c).hom
      have : I.Additive := hJ c
      have : (I ⋙ mapHo (levelFibreIso (q := q) (j := j) hφ₀ c).inv).Faithful := by
        rw [← mapHo_comp, Iso.hom_inv_id, show mapHo (𝟙 (InfinityCat.fibre p (nerveEquiv.symm c) :
            SSet.{u + 1})) = 𝟭 _ from HomotopyCategory.functor_ext (fun _ => rfl) fun _ _ _ =>
          ((Category.id_comp _).trans (Category.comp_id _)).symm]
        infer_instance
      have : I.Faithful := Functor.Faithful.of_comp I (mapHo (levelFibreIso hφ₀ c).inv)
      have h := I.map_injective ((map_mappedHom_add hφ₀ hi
        (familyOver.colourFibre_obj_value hr ha c) (familyOver.colourFibre_obj_value hr hb c)
        hind n n').trans (I.map_add).symm)
      rw [familyOver.valueHom, familyOver.valueHom, familyOver.valueHom]
      refine (congrArg (fun f => eqToHom _ ≫ f ≫ eqToHom _) h).trans ?_
      rw [Preadditive.add_comp, Preadditive.comp_add]
  let F₁ := fun c : B => colourFunctor (isOperatorCategory_homotopyIndex C₁)
    (isOperatorCategory_homotopyIndex (familyOver.pointSections hq (levelBase ψ)
      (nerveEquiv.symm c))) (ofSymMon (hr c).isSymmetricMonoidalFunctor)
  let σ : ∀ c, Λ c → End (X x c) := fun c l =>
    familyOver.valueHom hr (hmem x) (hmem x) (supportedLevelMap_snd ψ hi) (hsec' x) (hsec' x)
      (rightAct (σ₀ c l) ((F₁ c).obj (colourAt C₁ (ξ.app _ x))))
  have hpair₁ : ∀ a, ∃ M, Nonempty (ExactPairing (Dc.obj a) M) := fun a => by
    obtain ⟨M, ⟨pr⟩⟩ := hpair a
    exact ⟨R₁.obj M, ⟨@Functor.Monoidal.mapExactPairing _ _ _ _ _ _ R₁ _ _ _ pr⟩⟩
  have he₁ : ∀ a, IsTransposeUniversal (e₁ a) := fun a => by
    obtain ⟨M, ⟨pr⟩⟩ := hpair a
    exact @IsTransposeUniversal.map_of_exactPairing _ _ _ _ _ _ R₁ _ _ _ _ _ pr _ (he₀ a)
  obtain ⟨κ, φ, hκσ, hκT, hκθ, hφκ, hsum⟩ := familyOver.exists_twistedImages hr
    (supportedLevelMap_snd ψ hi) (fun a => hmem (z a)) (hmem x) (fun a => hsec' (z a)) (hsec' x)
    (fun a => hcart (z a)) Dc hpair₁ e₁ he₁ @m @hm hval_add σ₀ σ (fun c l => rfl)
    smul app tr push P Q hPσ hPD hPθ hPQ
  have hz : ∀ {a b : ι} (h : a ≤ b) c,
      (mapHo (value p Set.univ c)).map ((mapHo v).map ((mapHo Θ).map (zmap h))) =
        familyOver.valueHom hr (hmem (z b)) (hmem (z a)) (supportedLevelMap_snd ψ hi)
          (hsec' (z b)) (hsec' (z a)) ((F₁ c).map (m h)) := fun h c => by
    refine Eq.trans ?_ (familyOver.map_value_eq_valueHom hr (supportedLevelMap_snd ψ hi)
      (hval' c) (hE c) (hmem _) (hmem _) (hsec' _) (hsec' _) (zmap h))
    refine congrArg (mapHo (value p Set.univ c)).map ?_
    exact ((Functor.congr_hom (mapHo_comp Θ v) (zmap h)).trans
      ((Category.id_comp _).trans (Category.comp_id _))).symm
  refine ⟨σ, κ, φ, fun c l M' hM b => ?_, hκσ,
    fun {a b} h c n => (congrArg (· ≫ κ a c n) (hz h c)).trans (hκT h c n), hκθ, hφκ,
    fun {a b} h c n f n' hn => (hz h c).trans (hsum h c f n' (hPsum h c f n' hn))⟩
  -- scalars act through homology
  obtain ⟨hO, hσl⟩ := hσf c
  have hsc : (familyOver.colourFibre hq (levelBase ψ) (nerveEquiv.symm c)).map (σ₀ c l) =
      (ν c ≪≫ eqToIso hO.symm).hom ≫
        (mapHo (moduleToFibre (levelBase_app_eq (j := j) hφ₀ c))).map (scalarEnd (t c l) _) ≫
          (ν c ≪≫ eqToIso hO.symm).inv := by
    rw [hσ₀ c l, hσl l]
    simp only [Iso.trans_hom, Iso.trans_inv, eqToIso, Category.assoc]
    erw [Category.assoc, Category.assoc]
    rfl
  let I := mapHo (levelFibreIso (q := q) (j := j) hφ₀ c).hom
  let o := familyOver.value_obj_eq (hmem x) (supportedLevelMap_snd ψ hi) (hsec' x) c
  have hA := map_mappedHom_rightAct hφ₀ hi (familyOver.colourFibre_obj_value hr (hmem x) c) hind
    (t c l) (ν c ≪≫ eqToIso hO.symm) hsc hM (eqToIso (congrArg I.obj o).symm ≪≫ b)
  change I.map (eqToHom o ≫ _ ≫ eqToHom o.symm) = _
  rw [I.map_comp, I.map_comp, hA, eqToHom_map, eqToHom_map]
  exact conj_eqToIso_trans _ _ _ b _

end DerivedGeometry.Prestack

end
