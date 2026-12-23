import Canon.AlgebraicTopology.Spectrum.Symmetric.Homology
import Canon.AlgebraicTopology.CohomologyOperation.Basic

universe w v v' u u' u₀

open CategoryTheory MonoidalCategory Opposite

namespace SymmetricSpectrum.HomotopySetting

section Generalized

variable {C : Type u} [Category.{v} C] (S : HomotopySetting.{w} C)
  {D : Type u'} [Category.{v'} D] (L : C ⥤ D) [L.IsLocalization S.stableEquivalence]
  [MonoidalCategory D]

/-- Sphere coefficients, `𝕊_k(γX) ≅ π_k X` (`E = 𝕊`, the unit of `∧^L`). -/
theorem generalizedHomology_unit_obj (k : ℤ) (X : C) :
    Nonempty ((S.generalizedHomology L (𝟙_ D) k).obj (L.obj X) ≅ (S.trueHomotopy k).obj X) :=
  ⟨(S.trueHomotopyLift L k).mapIso (λ_ (L.obj X)) ≪≫
    (Localization.Lifting.iso L S.stableEquivalence (S.trueHomotopy k)
      (S.trueHomotopyLift L k)).app X⟩

/-- Coefficients: `E_k(𝕊) ≅ π_k E` for a symmetric spectrum `E`. -/
theorem generalizedHomology_obj_unit (E : C) (k : ℤ) :
    Nonempty ((S.generalizedHomology L (L.obj E) k).obj (𝟙_ D) ≅ (S.trueHomotopy k).obj E) :=
  ⟨(S.trueHomotopyLift L k).mapIso (ρ_ (L.obj E)) ≪≫
    (Localization.Lifting.iso L S.stableEquivalence (S.trueHomotopy k)
      (S.trueHomotopyLift L k)).app E⟩

/-- Test (Schwede p. 276), set form: `E^k(𝕊) = [𝕊, E]_{-k} ≃ π_{-k} E`, through the unit
`γ𝕊 ≅ 𝟙` and the representability `SHC(S^{-k}, E) ≃ π_{-k} E` of a sphere pairing datum. -/
theorem generalizedCohomology_sphere [SymmetricCategory D] [Preadditive D]
    (P : SpherePairingData S L) (E : D) (k : ℤ) :
    Nonempty ((S.generalizedCohomology L E k).obj (op (L.obj S.sphere)) ≃
      (S.trueHomotopyLift L (-k)).obj E) :=
  ⟨((whiskerLeftIso (S.sphereObj L (-k)) P.unitIso ≪≫ ρ_ _).homCongr (Iso.refl E)).trans
    (P.evalEquiv (-k) E)⟩

/-- Degree zero: `E^0(X) = [X, E]_0 ≅ SHC(X, E)` as groups, through `S⁰ = 𝕊 ≅ 𝟙`. -/
theorem generalizedCohomology_zero [Preadditive D] (P : SpherePairingData S L) (E X : D) :
    Nonempty ((S.generalizedCohomology L E 0).obj (op X) ≅ (preadditiveYoneda.obj E).obj (op X)) :=
  ⟨(preadditiveYoneda.obj E).mapIso (whiskerRightIso P.unitIso X ≪≫ λ_ X).symm.op⟩

section Homology

variable [SymmetricCategory D] {S₁ : D} (e : S.localizedSuspension L ≅ tensorLeft S₁)

/-- `Σ : E_k(X) ≅ E_{1+k}(ΣX)` is natural in `X`. -/
theorem homologySuspIso_natural (E : D) (k : ℤ) {X Y : D} (f : X ⟶ Y) :
    (S.generalizedHomology L E k).map f ≫ (S.homologySuspIso L e E k Y).hom =
      (S.homologySuspIso L e E k X).hom ≫
        (S.generalizedHomology L E (1 + k)).map ((S.localizedSuspension L).map f) := by
  simp only [homologySuspIso, generalizedHomology]
  simp only [Functor.comp_obj, curriedTensor_obj_obj, Functor.comp_map, curriedTensor_obj_map,
    Functor.mapIso_symm, Iso.trans_hom, Iso.app_hom, Iso.symm_hom, Functor.mapIso_inv,
    NatTrans.naturality_assoc, Category.assoc, NatIso.cancel_natIso_hom_left]
  simp only [← Functor.map_comp]
  congr 1
  simp only [smashSuspIso, suspSmashIso, curriedTensor_obj_obj, Iso.trans_assoc, Iso.trans_inv,
    Functor.mapIso_inv, Iso.symm_inv, Iso.app_hom, NatTrans.naturality, curriedTensor_obj_map,
    Category.assoc, whiskerRightIso_inv, Iso.app_inv, BraidedCategory.braiding_inv_naturality_left,
    BraidedCategory.braiding_tensor_right_inv, Iso.inv_hom_id_assoc, NatTrans.naturality_assoc,
    NatIso.cancel_natIso_hom_left]
  have h := e.inv.naturality f
  dsimp at h
  rw [← MonoidalCategory.whiskerLeft_comp, ← h]
  rw [← SymmetricCategory.braiding_swap_eq_inv_braiding Y E,
    ← SymmetricCategory.braiding_swap_eq_inv_braiding X E]
  simp only [whiskerLeft_hom_inv_assoc, associator_inv_naturality_right_assoc]
  rw [whisker_exchange_assoc]
  simp only [tensor_whiskerLeft, Category.assoc, Iso.inv_hom_id_assoc, whiskerLeft_comp]

/-- For `E = 𝕊` (the unit), `Σ` is the descended suspension iso `S¹ ∧ −` of `π_*`, up to the
left unitors (no sign). -/
theorem homologySuspIso_unit (k : ℤ) (X : D) :
    (S.homologySuspIso L e (𝟙_ D) k X).hom =
      (S.trueHomotopyLift L k).map (λ_ X).hom ≫ (S.localizedTrueSuspIso L k).hom.app X ≫
        (S.trueHomotopyLift L (1 + k)).map (λ_ ((S.localizedSuspension L).obj X)).inv := by
  simp only [homologySuspIso]
  have h := (S.localizedTrueSuspIso L k).hom.naturality (λ_ X).hom
  dsimp at h ⊢
  rw [reassoc_of% h]
  simp only [← Functor.map_comp]
  congr 2
  simp only [smashSuspIso, suspSmashIso, curriedTensor_obj_obj, Iso.trans_assoc, Iso.trans_inv,
    Functor.mapIso_inv, braiding_inv_tensorUnit_right, Functor.map_comp, Iso.symm_inv, Iso.app_hom,
    Category.assoc, NatTrans.naturality, curriedTensor_obj_map, whiskerLeft_rightUnitor_inv,
    NatTrans.naturality_assoc, Iso.hom_inv_id, Category.comp_id, whiskerRightIso_inv, Iso.app_inv,
    whiskerRight_id, Iso.inv_hom_id_assoc, braiding_inv_tensorUnit_left]
  have h2 := e.hom.naturality (λ_ X).hom
  dsimp at h2
  rw [← reassoc_of% h2, Iso.hom_inv_id_app_assoc]

variable (Φ : PointedSSet.{u₀} ⥤ C) (μ : Φ ⋙ L ⋙ tensorRight S₁ ≅
  Prod.sectL _ PointedSSet.circle ⋙ PointedSSet.smash ⋙ Φ ⋙ L)

/-- `− ∧ S¹ : E_k(K) ≅ E_{1+k}(K ∧ S¹)` is natural in the based simplicial set `K`. -/
theorem simplicialHomologySuspIso_natural (E : D) (k : ℤ) {K K' : PointedSSet.{u₀}}
    (g : K ⟶ K') :
    (S.generalizedHomology L E k).map (L.map (Φ.map g)) ≫
        (S.simplicialHomologySuspIso L e Φ μ E k K').hom =
      (S.simplicialHomologySuspIso L e Φ μ E k K).hom ≫
        (S.generalizedHomology L E (1 + k)).map
          (L.map (Φ.map (PointedSSet.smash.map (g, 𝟙 PointedSSet.circle)))) := by
  have hS := S.homologySuspIso_natural L e E k (L.map (Φ.map g))
  have hμ := μ.hom.naturality g
  simp only [generalizedHomology, Functor.comp_map] at hS ⊢
  dsimp at hμ hS
  simp only [simplicialHomologySuspIso, curriedTensor_obj_map, Iso.trans_hom,
    Functor.mapIso_hom, whiskerLeftIso_hom, Iso.app_hom, ← Functor.map_comp, ← whiskerLeft_comp,
    reassoc_of% hS, NatTrans.naturality_assoc, Category.assoc, Iso.cancel_iso_hom_left]
  congr 2
  change _ ≫ _ ≫ (β_ S₁ _).hom ≫ μ.hom.app K' = _ ≫ ((β_ S₁ _).hom ≫ μ.hom.app K) ≫
    L.map (Φ.map (PointedSSet.smash.map ((Prod.sectL _ PointedSSet.circle).map g)))
  rw [BraidedCategory.braiding_naturality_right_assoc, hμ]
  erw [Category.assoc]

/-- For `E = 𝕊`, `− ∧ S¹` is the descended `S¹ ∧ −` of `π_*` followed by
`Σ(Σ^∞K) ≅ Σ^∞K ∧^L S¹ ≅ Σ^∞(K ∧ S¹)`, up to the left unitors (no sign). -/
theorem simplicialHomologySuspIso_unit (k : ℤ) (K : PointedSSet.{u₀}) :
    (S.simplicialHomologySuspIso L e Φ μ (𝟙_ D) k K).hom =
      (S.trueHomotopyLift L k).map (λ_ _).hom ≫
        (S.localizedTrueSuspIso L k).hom.app (L.obj (Φ.obj K)) ≫
          (S.trueHomotopyLift L (1 + k)).map
            ((e.app _ ≪≫ β_ S₁ _ ≪≫ μ.app K).hom ≫ (λ_ _).inv) := by
  simp only [simplicialHomologySuspIso, Iso.trans_hom, Functor.mapIso_hom, whiskerLeftIso_hom,
    S.homologySuspIso_unit L e, Category.assoc, ← Functor.map_comp]
  congr 3
  rw [← leftUnitor_inv_naturality]
  change ((e.app _).hom ≫ (β_ S₁ _).hom ≫ μ.hom.app K) ≫ _ = _
  erw [Category.assoc, Category.assoc]
  rfl

end Homology

section Cohomology

variable [SymmetricCategory D] [Preadditive D] (P : SpherePairingData S L)
  [∀ m n, IsIso (P.spherePairing m n)] (e : S.localizedSuspension L ≅ tensorLeft (S.sphereObj L 1))

omit [SymmetricCategory D] in
/-- `ν*` is Schwede's (4.9) grading shift `ν^* : [X, E]_{-k} → [ΣX, E]_{-k-1}`
(`gradedHomSuspSource` at `n = -k-1`, after `-k-1+1 = -k`), with no sign. -/
theorem cohomologySuspIso_hom_apply (E : D) (k : ℤ) (X : D)
    (f : S.sphereObj L (-k) ⊗ X ⟶ E) :
    (S.cohomologySuspIso L P e E k X).hom.hom f = P.gradedHomSuspSource e (-(k + 1))
      ((eqToHom (congrArg (S.sphereObj L) (by omega)) ▷ X) ≫ f) := by
  change ((P.gradingShiftIso e _ X).hom ≫
    (eqToHom (congrArg (S.sphereObj L) (by omega)) ▷ X)) ≫ f = _
  rw [Category.assoc]
  rfl

omit [SymmetricCategory D] in
/-- `ν* : E^k(X) ≅ E^{k+1}(ΣX)` is natural in `X`. -/
theorem cohomologySuspIso_natural (E : D) (k : ℤ) {X Y : D} (f : X ⟶ Y) :
    (S.generalizedCohomology L E k).map f.op ≫ (S.cohomologySuspIso L P e E k X).hom =
      (S.cohomologySuspIso L P e E k Y).hom ≫
        (S.generalizedCohomology L E (k + 1)).map ((S.localizedSuspension L).map f).op := by
  have hν : (P.gradingShiftIso e (-(k + 1)) X).hom ≫ (S.sphereObj L (-(k + 1) + 1) ◁ f) =
      (S.sphereObj L (-(k + 1)) ◁ (S.localizedSuspension L).map f) ≫
        (P.gradingShiftIso e (-(k + 1)) Y).hom := by
    have he := e.hom.naturality f
    dsimp at he
    simp only [SpherePairingData.gradingShiftIso, Iso.trans_hom, whiskerLeftIso_hom, Iso.app_hom,
      Iso.symm_hom, whiskerRightIso_hom, Category.assoc, ← whisker_exchange]
    rw [← associator_inv_naturality_right_assoc, ← whiskerLeft_comp_assoc, ← he,
      whiskerLeft_comp_assoc]
  have h : S.sphereObj L (-(k + 1) + 1) = S.sphereObj L (-k) :=
    congrArg (S.sphereObj L) (by omega)
  have key (g : S.sphereObj L (-k) ⊗ Y ⟶ E) :
      ((P.gradingShiftIso e _ X).hom ≫ (eqToHom h ▷ X)) ≫ (S.sphereObj L (-k) ◁ f) ≫ g =
        (S.sphereObj L (-(k + 1)) ◁ (S.localizedSuspension L).map f) ≫
          ((P.gradingShiftIso e _ Y).hom ≫ (eqToHom h ▷ Y)) ≫ g := by
    rw [Category.assoc, ← whisker_exchange_assoc, reassoc_of% hν]
    simp only [Category.assoc]
  ext g
  exact key g

variable (Φ : PointedSSet.{u₀} ⥤ C) (μ : Φ ⋙ L ⋙ tensorRight (S.sphereObj L 1) ≅
  Prod.sectL _ PointedSSet.circle ⋙ PointedSSet.smash ⋙ Φ ⋙ L)

/-- `− ∧ S¹ : E^k(K) ≅ E^{k+1}(K ∧ S¹)` is natural in the based simplicial set `K`. -/
theorem simplicialCohomologySuspIso_natural (E : D) (k : ℤ) {K K' : PointedSSet.{u₀}}
    (g : K ⟶ K') :
    (S.generalizedCohomology L E k).map (L.map (Φ.map g)).op ≫
        (S.simplicialCohomologySuspIso L P e Φ μ E k K).hom =
      (S.simplicialCohomologySuspIso L P e Φ μ E k K').hom ≫
        (S.generalizedCohomology L E (k + 1)).map
          (L.map (Φ.map (PointedSSet.smash.map (g, 𝟙 PointedSSet.circle)))).op := by
  have h : S.sphereObj L (-(k + 1) + 1) = S.sphereObj L (-k) :=
    congrArg (S.sphereObj L) (by omega)
  have hι : (S.localizedSuspension L).map (L.map (Φ.map g)) ≫
      (e.app _ ≪≫ β_ (S.sphereObj L 1) _ ≪≫ μ.app K').hom =
        (e.app _ ≪≫ β_ (S.sphereObj L 1) _ ≪≫ μ.app K).hom ≫
          L.map (Φ.map (PointedSSet.smash.map ((Prod.sectL _ PointedSSet.circle).map g))) := by
    have hμ := μ.hom.naturality g
    dsimp at hμ
    dsimp only [Functor.comp_obj, Prod.sectL_obj]
    simp only [Iso.trans_hom, Iso.app_hom]
    rw [e.hom.naturality_assoc]
    dsimp
    rw [BraidedCategory.braiding_naturality_right_assoc, hμ]
    simp only [Category.assoc]
  have hι' : (e.app _ ≪≫ β_ (S.sphereObj L 1) _ ≪≫ μ.app K).inv ≫
      (S.localizedSuspension L).map (L.map (Φ.map g)) =
        L.map (Φ.map (PointedSSet.smash.map ((Prod.sectL _ PointedSSet.circle).map g))) ≫
          (e.app _ ≪≫ β_ (S.sphereObj L 1) _ ≪≫ μ.app K').inv := by
    rw [Iso.inv_comp_eq, ← reassoc_of% hι, Iso.hom_inv_id, Category.comp_id]
  have key (g' : S.sphereObj L (-k) ⊗ L.obj (Φ.obj K') ⟶ E) :
      (S.sphereObj L (-(k + 1)) ◁ (e.app _ ≪≫ β_ (S.sphereObj L 1) _ ≪≫ μ.app K).inv) ≫
        ((P.gradingShiftIso e _ _).hom ≫ (eqToHom h ▷ _)) ≫
          (S.sphereObj L (-k) ◁ L.map (Φ.map g)) ≫ g' =
      (S.sphereObj L (-(k + 1)) ◁
          L.map (Φ.map (PointedSSet.smash.map ((Prod.sectL _ PointedSSet.circle).map g)))) ≫
        (S.sphereObj L (-(k + 1)) ◁ (e.app _ ≪≫ β_ (S.sphereObj L 1) _ ≪≫ μ.app K').inv) ≫
          ((P.gradingShiftIso e _ _).hom ≫ (eqToHom h ▷ _)) ≫ g' := by
    have hc : ((P.gradingShiftIso e _ _).hom ≫ (eqToHom h ▷ _)) ≫
        (S.sphereObj L (-k) ◁ L.map (Φ.map g)) ≫ g' =
          (S.sphereObj L (-(k + 1)) ◁ (S.localizedSuspension L).map (L.map (Φ.map g))) ≫
            ((P.gradingShiftIso e _ _).hom ≫ (eqToHom h ▷ _)) ≫ g' :=
      congrArg (fun φ => φ.hom g') (S.cohomologySuspIso_natural L P e E k (L.map (Φ.map g)))
    rw [hc, ← whiskerLeft_comp_assoc, hι', whiskerLeft_comp_assoc]
  ext g'
  exact key g'

/-- `− ∧ S¹` on `E^*` is Schwede's (4.9) `ν^*` (`gradedHomSuspSource`) followed by
precomposition with the inverse of `Σ(Σ^∞K) ≅ S¹ ∧^L Σ^∞K ≅ Σ^∞K ∧^L S¹ ≅ Σ^∞(K ∧ S¹)`, with no
sign. -/
theorem simplicialCohomologySuspIso_hom_apply (E : D) (k : ℤ) (K : PointedSSet.{u₀})
    (f : S.sphereObj L (-k) ⊗ L.obj (Φ.obj K) ⟶ E) :
    (S.simplicialCohomologySuspIso L P e Φ μ E k K).hom.hom f =
      (S.sphereObj L (-(k + 1)) ◁ (e.app _ ≪≫ β_ (S.sphereObj L 1) _ ≪≫ μ.app K).inv) ≫
        P.gradedHomSuspSource e (-(k + 1))
          ((eqToHom (congrArg (S.sphereObj L) (by omega)) ▷ _) ≫ f) := by
  change _ ≫ ((P.gradingShiftIso e _ _).hom ≫
    (eqToHom (congrArg (S.sphereObj L) (by omega)) ▷ _)) ≫ f = _
  rw [Category.assoc]
  rfl

end Cohomology

end Generalized

section Ordinary

open SSet.SymmetricSpectrum (bimorphisms eilenbergMacLane smash ev freeAdjunction
  toSymmetricSequence)

variable (S : HomotopySetting.{w} SSet.SymmetricSpectrum.{u}) (A : Type u) [AddCommGroup A]

/-- `H_k(X, A)` is a true homotopy group: a stable equivalence `HA ∧ X → Y` identifies it with
`π_k Y` (fails for the naive `π̂_k`). -/
theorem ordinaryHomology_stableEquivalence (k : ℤ) (X Y : SSet.SymmetricSpectrum.{u})
    [(bimorphisms (eilenbergMacLane A) X).IsCorepresentable]
    (f : smash (eilenbergMacLane A) X ⟶ Y) (hf : S.stableEquivalence f) :
    Nonempty (S.ordinaryHomology A k X ≅ (S.trueHomotopy k).obj Y) :=
  ⟨@asIso _ _ _ _ ((S.trueHomotopy k).map f) (S.isIso_naive k _ (S.stableEquivalence_Q f hf)
    (S.isOmegaSpectrum_Q _) (S.isOmegaSpectrum_Q _))⟩

variable {D : Type u'} [Category.{v'} D] (L : SSet.SymmetricSpectrum.{u} ⥤ D)
  [L.IsLocalization S.stableEquivalence]

/-- `H_k(X, A) ≅ (HA)_k(γX) = π_k(γHA ∧^L γX)` when the point-set smash computes the derived one
(`HA` flat: `γ(HA ∧ X) ≅ γHA ∧^L γX`). -/
theorem ordinaryHomology_flat [MonoidalCategory D] (k : ℤ) (X : SSet.SymmetricSpectrum.{u})
    [(bimorphisms (eilenbergMacLane A) X).IsCorepresentable]
    (φ : L.obj (smash (eilenbergMacLane A) X) ≅ L.obj (eilenbergMacLane A) ⊗ L.obj X) :
    Nonempty (S.ordinaryHomology A k X ≅
      (S.generalizedHomology L (L.obj (eilenbergMacLane A)) k).obj (L.obj X)) :=
  ⟨((Localization.Lifting.iso L S.stableEquivalence (S.trueHomotopy k)
      (S.trueHomotopyLift L k)).app _).symm ≪≫ (S.trueHomotopyLift L k).mapIso φ⟩

/-- `H^k(γ𝕊, A) ≃ π_{-k}(HA)` (set form), through `γ𝕊 ≅ 𝟙` and `SHC(S^{-k}, γHA) ≃ π_{-k}(HA)`
of a sphere pairing datum. -/
theorem ordinaryCohomology_sphere [MonoidalCategory D] [SymmetricCategory D] [Preadditive D]
    (P : SpherePairingData S L) (k : ℤ) :
    Nonempty ((S.ordinaryCohomology A L k).obj (op (L.obj S.sphere)) ≃
      (S.trueHomotopy (-k)).obj (eilenbergMacLane A)) :=
  ⟨(generalizedCohomology_sphere S L P _ k).some.trans
    ((Localization.Lifting.iso L S.stableEquivalence (S.trueHomotopy (-k))
      (S.trueHomotopyLift L (-k))).app _).addCommGroupIsoToAddEquiv.toEquiv⟩

/-- Test, reduced to the homotopy of `HA`: `H^0(γ𝕊, A) ≃ π_0(HA)` (set form). -/
theorem ordinaryCohomology_sphere_zero [MonoidalCategory D] [SymmetricCategory D]
    [Preadditive D] (P : SpherePairingData S L) :
    Nonempty ((S.ordinaryCohomology A L 0).obj (op (L.obj S.sphere)) ≃
      (S.trueHomotopy 0).obj (eilenbergMacLane A)) :=
  ordinaryCohomology_sphere S A L P 0

variable [toSymmetricSequence.{u}.IsRightAdjoint]

/-- (6.22) on the adjoint of a map `g : F_kK → HA` is `γ(g)`: `f̂` is the map freely generated
by `f`. -/
theorem eilenbergMacLaneComparison_homEquiv (k : ℕ) {K : PointedSSet.{u}}
    (g : (SSet.SymmetricSpectrum.free k).obj K ⟶ eilenbergMacLane A) :
    S.eilenbergMacLaneComparison A L k ((freeAdjunction k).homEquiv _ _ g) = L.map g := by
  simp only [eilenbergMacLaneComparison, Equiv.symm_apply_apply]

/-- (6.22) is natural in the based simplicial set: `(g ≫ f)^ = F_k(g) ≫ f̂` (`f ↦ f*(ι)`
pulls back along `g`). -/
theorem eilenbergMacLaneComparison_comp (k : ℕ) {K K' : PointedSSet.{u}} (g : K' ⟶ K)
    (f : K ⟶ (ev k).obj (eilenbergMacLane A)) :
    S.eilenbergMacLaneComparison A L k (g ≫ f) =
      L.map ((SSet.SymmetricSpectrum.free k).map g) ≫ S.eilenbergMacLaneComparison A L k f := by
  simp only [eilenbergMacLaneComparison, ← L.map_comp]
  congr 1
  exact (freeAdjunction k).homEquiv_naturality_left_symm g f

/-- Degenerate case: the constant map `K → * → (HA)_k` (through the point `*`) goes to a morphism
that factors through `γ(F_k*)`, as `γF_k(K → *)` followed by the image of `* → (HA)_k`. -/
theorem eilenbergMacLaneComparison_const (k : ℕ) (K : PointedSSet.{u}) :
    S.eilenbergMacLaneComparison A L k
        (Under.homMk (CartesianMonoidalCategory.toUnit K.right)
            (CartesianMonoidalCategory.toUnit_unique _ _) ≫
          (Under.mkIdInitial (X := 𝟙_ SSet.{u})).to ((ev k).obj (eilenbergMacLane A))) =
      L.map ((SSet.SymmetricSpectrum.free k).map (Under.homMk
          (CartesianMonoidalCategory.toUnit K.right)
            (CartesianMonoidalCategory.toUnit_unique _ _) :
            K ⟶ Under.mk (𝟙 (𝟙_ SSet.{u})))) ≫
        S.eilenbergMacLaneComparison A L k
          ((Under.mkIdInitial (X := 𝟙_ SSet.{u})).to ((ev k).obj (eilenbergMacLane A))) :=
  eilenbergMacLaneComparison_comp S A L k _ _

/-- The class `[f] ∈ H̃ᵏ(K; A) = π₀ Map_*(K, A[Sᵏ])` (Schwede Definition 10.5,
`PointedSSet.reducedCohomology`) of a based map `f : K → A[Sᵏ] = (HA)_k`: the `π₀` class of the
vertex `K × Δ[0] → K → A[Sᵏ]`. -/
noncomputable def eilenbergMacLaneClass (k : ℕ) {K : PointedSSet.{u}}
    (f : K ⟶ (ev k).obj (eilenbergMacLane A)) : (PointedSSet.reducedCohomology A k).obj (op K) :=
  SSet.π₀.mk (X := SSet.relMappingSpace (Arrow.mk K.hom)
      (Under.mk ((eilenbergMacLane A).base k)))
    ⟨CartesianMonoidalCategory.fst _ _ ≫ f.right, by
      change K.hom ▷ _ ≫ CartesianMonoidalCategory.fst _ _ ≫ f.right =
        CartesianMonoidalCategory.toUnit _ ≫ (eilenbergMacLane A).base k
      rw [← Category.assoc, CartesianMonoidalCategory.whiskerRight_fst, Category.assoc, Under.w f]
      congr 1⟩

end Ordinary

end SymmetricSpectrum.HomotopySetting
