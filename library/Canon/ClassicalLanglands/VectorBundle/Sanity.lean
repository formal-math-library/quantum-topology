import Canon.ClassicalLanglands.VectorBundle
import Canon.Lemmas.ClassicalLanglands.CurveBridge.EvalTensor
import Canon.Lemmas.ClassicalLanglands.CurveBridge.OperationFrames
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Geometry.BundlePullback

/-!
# Tests of duals, determinants, tensor powers and their comparisons with pullback
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite TopologicalSpace

namespace AlgebraicGeometry.Scheme.Modules.VectorBundleSanity

open ClassicalLanglands.CurveBridge

variable {X Y : Scheme.{u}}

/-- The one frame of the structure sheaf. -/
theorem isFrame_one (U : X.Opens) :
    IsFrame (structureModule X) fun _ : Fin 1 => (show Γ(structureModule X, U) from (1 : Γ(X, U))) := by
  intro V h
  convert! (Equiv.funUnique (Fin 1) Γ(X, V)).bijective using 1
  funext a
  simp only [frameMap, Finset.univ_unique, Finset.sum_singleton]
  change a 0 * X.presheaf.map (homOfLE h).op (1 : Γ(X, U)) = a 0
  rw [map_one, mul_one]

/-- A map out of a pullback takes a pulled back section to the value of its adjunct. -/
theorem symm_app_pullbackSec (g : X ⟶ Y) {M : Y.Modules} {N : X.Modules}
    (ψ : M ⟶ (pushforward g).obj N) {U : Y.Opens} (m : Γ(M, U)) :
    (((pullbackPushforwardAdjunction g).homEquiv M N).symm ψ).app (g ⁻¹ᵁ U)
      (pullbackSec g M U m) = ψ.app U m := by
  have h := Equiv.apply_symm_apply ((pullbackPushforwardAdjunction g).homEquiv M N) ψ
  rw [Adjunction.homEquiv_unit] at h
  exact congrArg (fun χ : M ⟶ (pushforward g).obj N => χ.app U m) h

/-- **Evaluation**: `m ⊗ φ` goes to `φ(m)`. -/
theorem dualEval_app_tmul (M : X.Modules) {U : X.Opens} (m : Γ(M, U)) (φ : functionals M U) :
    (dualEval M).app U (tmul m (show Γ(dual M, U) from φ)) = φ.1 ⟨U, le_rfl⟩ m :=
  tensorDesc_app_tmul _ _ m _

/-- `g^*(m ⊗ n)` goes to `g^*m ⊗ g^*n`. -/
theorem tensorPullback_app (g : X ⟶ Y) (M N : Y.Modules) {U : Y.Opens} (m : Γ(M, U))
    (n : Γ(N, U)) :
    (tensorPullback g M N).app (g ⁻¹ᵁ U) (pullbackSec g (tensorObj M N) U (tmul m n)) =
      tmul (pullbackSec g M U m) (pullbackSec g N U n) := by
  rw [tensorPullback]
  exact (symm_app_pullbackSec g _ _).trans (tensorDesc_app_tmul _ _ m n)

/-- The pullback of a wedge is the wedge of the pullbacks. -/
theorem detPullback_app (g : X ⟶ Y) (M : Y.Modules) {r : ℕ} {U : Y.Opens}
    (m : Fin r → Γ(M, U)) :
    (detPullback g M r).app (g ⁻¹ᵁ U)
        (pullbackSec g (det M r) U (wedge (exteriorPower.ιMulti Γ(Y, U) r m))) =
      wedge (exteriorPower.ιMulti Γ(X, g ⁻¹ᵁ U) r fun j => pullbackSec g M U (m j)) := by
  rw [detPullback]
  refine (symm_app_pullbackSec g _ _).trans ?_
  refine (ClassicalLanglands.CurveBridge.sheafifyLift_app _ (op U) _).trans ?_
  exact exteriorPower.alternatingMapLinearEquiv_apply_ιMulti (R := Γ(Y, U)) (M := Γ(M, U))
    (N := Γ((pushforward g).obj (det ((pullback g).obj M) r), U)) _ m

/-- A pulled back functional takes on a pulled back section the pulled back value. -/
theorem dualPullback_app (g : X ⟶ Y) (M : Y.Modules) {U : Y.Opens} (φ : functionals M U)
    (m : Γ(M, U)) :
    ((dualPullback g M).app (g ⁻¹ᵁ U) (pullbackSec g (dual M) U φ) :
        functionals ((pullback g).obj M) (g ⁻¹ᵁ U)).1 ⟨g ⁻¹ᵁ U, le_rfl⟩ (pullbackSec g M U m) =
      g.app U (φ.1 ⟨U, le_rfl⟩ m) := by
  rw [dualPullback]
  refine (congrArg (fun z : functionals ((pullback g).obj M) (g ⁻¹ᵁ U) =>
    z.1 ⟨g ⁻¹ᵁ U, le_rfl⟩ (pullbackSec g M U m)) (symm_app_pullbackSec g _ (show Γ(dual M, U) from φ))).trans ?_
  change resRing _ ((((pullbackPushforwardAdjunction g).homEquiv _ _).symm
    (extendFunctional g φ)).app (g ⁻¹ᵁ U) (pullbackSec g M U m)) = _
  refine (congrArg _ (symm_app_pullbackSec g (extendFunctional g φ) m)).trans ?_
  change resRing _ (pullbackValue g φ U m) = _
  rw [pullbackValue, ← φ.2 U (U ⊓ U) le_rfl inf_le_left m, appLE_resRing]
  exact (resRing_resRing _ _ _).trans
    (ConcreteCategory.congr_hom (X.presheaf.map_id (op (g ⁻¹ᵁ U))) _)

/-- The functions pull back. -/
theorem unitPullback_app (g : X ⟶ Y) {U : Y.Opens} (r : Γ(Y, U)) :
    (unitPullback g).app (g ⁻¹ᵁ U) (pullbackSec g (structureModule Y) U r) = g.app U r := by
  rw [unitPullback]
  exact symm_app_pullbackSec g _ (show Γ(structureModule Y, U) from r)

/-- Two exchanged factors change the sign of a wedge. -/
theorem wedge_swap {M : X.Modules} {U : X.Opens} (m n : Γ(M, U)) :
    wedge (exteriorPower.ιMulti Γ(X, U) 2 ![n, m]) =
      - wedge (exteriorPower.ιMulti Γ(X, U) 2 ![m, n]) := by
  rw [← map_neg]
  congr 1
  have h := (exteriorPower.ιMulti Γ(X, U) 2).map_swap (M := Γ(M, U)) ![m, n]
    (i := 0) (j := 1) (by decide)
  refine (congrArg _ ?_).trans h
  funext i; fin_cases i <;> rfl

/-- The determinant of the structure sheaf is free of rank one, its tensor square too. -/
theorem isFrame_det_one (U : X.Opens) :
    IsFrame (det (structureModule X) 1) fun _ : Fin 1 =>
      wedge (exteriorPower.ιMulti Γ(X, U) 1
        fun _ => (show Γ(structureModule X, U) from (1 : Γ(X, U)))) :=
  (isFrame_one U).det

/-- The square wedge of a line is zero. -/
theorem det_line_two_eq_zero (U : X.Opens) (s : Γ(det (structureModule X) 2, U)) : s = 0 := by
  let P := _root_.PresheafOfModules.exteriorPower (R := X.presheaf) (structureModule X).val 2
  have hb : ∀ (V : X.Opens) (h : V ≤ U), Function.Bijective
      (combination P (fun e : Fin 0 => (e.elim0 : P.obj (op U))) h) := fun V h => by
    let b : Module.Basis (Fin 1) Γ(X, V) Γ(X, V) := Module.Basis.singleton (Fin 1) _
    have hS : IsEmpty (Set.powersetCard (Fin 1) 2) := ⟨fun t => by
      simpa [Set.powersetCard.card_eq t] using t.1.card_le_univ⟩
    refine ⟨fun a a' _ => Subsingleton.elim a a', fun x => ⟨0, ?_⟩⟩
    have : Subsingleton (P.obj (op V)) := (b.exteriorPower 2).equivFun.toEquiv.subsingleton
    exact Subsingleton.elim _ _
  obtain ⟨a, rfl⟩ := (isFrame_toSheafify (P := P) hb U le_rfl).2 s
  simp [frameMap]
  rfl

/-- `O ⊗ … ⊗ O` is free of rank one in every power. -/
theorem exists_isFrame_tensorPower (U : X.Opens) :
    ∀ r, ∃ e : Γ(tensorPower (structureModule X) r, U),
      IsFrame (tensorPower (structureModule X) r) fun _ : Fin 1 => e
  | 0 => ⟨_, isFrame_one U⟩
  | r + 1 => by
    obtain ⟨e, he⟩ := exists_isFrame_tensorPower U r
    let u : Unique (Fin 1 × Fin 1) := ⟨⟨(0, 0)⟩, fun _ => Subsingleton.elim _ _⟩
    refine ⟨tmul e (show Γ(structureModule X, U) from (1 : Γ(X, U))), fun V h => ?_⟩
    convert! ((he.tmul (isFrame_one U)) V h).comp
      (Equiv.arrowCongr (Equiv.ofUnique (Fin 1) (Fin 1 × Fin 1)) (Equiv.refl Γ(X, V))).bijective using 1

/-- The dual of the structure sheaf is free of rank one on the identity. -/
theorem isFrame_dual_one (U : X.Opens) :
    IsFrame (dual (structureModule X)) fun i =>
      (show Γ(dual (structureModule X), U) from (isFrame_one U).dualFrame i) :=
  (isFrame_one U).isFrame_dualFrame

/-- The transpose is precomposition. -/
theorem dualMap_app {M N : X.Modules} (φ : M ⟶ N) {U : X.Opens} (ψ : functionals N U)
    (m : Γ(M, U)) :
    ((dualMap φ).app U ψ : functionals M U).1 ⟨U, le_rfl⟩ m = ψ.1 ⟨U, le_rfl⟩ (φ.app U m) :=
  rfl

/-- The wedge of the images. -/
theorem detMap_id (M : X.Modules) (r : ℕ) : detMap (𝟙 M) r = 𝟙 (det M r) :=
  (congrArg _ (_root_.PresheafOfModules.exteriorPowerMap_id (R := X.presheaf) M.val r)).trans
    ((_root_.PresheafOfModules.sheafification _).map_id _)

/-- **The dual, the determinant and the tensor square of a free module of rank two** are free of
ranks two, one and four. -/
theorem exists_rank_two (U : X.Opens) :
    ∃ (M : X.Modules) (d : Fin 2 → Γ(dual M, U)) (w : Γ(det M 2, U))
      (t : Fin 2 × Fin 2 → Γ(tensorObj M M, U)),
      IsFrame (dual M) d ∧ IsFrame (det M 2) (fun _ : Fin 1 => w) ∧
        IsFrame (tensorObj M M) t := by
  let M : X.Modules := SheafOfModules.free (R := X.ringCatSheaf) (ULift.{u} (Fin 2))
  obtain ⟨e, he⟩ : ∃ e : Fin 2 → Γ(M, U), IsFrame M e := by
    let b (i : ULift.{u} (Fin 2)) : structureModule X ⟶ M :=
      SheafOfModules.ιFree (R := X.ringCatSheaf) i
    refine ⟨fun i => (b ⟨i⟩).app U (show Γ(structureModule X, U) from (1 : Γ(X, U))),
      fun V h => ?_⟩
    convert! (bijective_sum_app_of_isIso (𝟙 M) V).comp
      (Equiv.arrowCongr Equiv.ulift.symm (Equiv.refl Γ(X, V))).bijective using 1
    funext a
    refine Fintype.sum_equiv Equiv.ulift.symm _ _ fun i => ?_
    show a i • sectionRes M h ((b ⟨i⟩).app U _) = (b ⟨i⟩).app V (a i)
    have h1 : sectionRes M h ((b ⟨i⟩).app U (show Γ(structureModule X, U) from (1 : Γ(X, U)))) =
        (b ⟨i⟩).app V (show Γ(structureModule X, V) from (1 : Γ(X, V))) :=
      (ConcreteCategory.congr_hom ((b ⟨i⟩).mapPresheaf.naturality (homOfLE h).op) _).symm.trans
        (congrArg ((b ⟨i⟩).app V) (map_one (X.presheaf.map (homOfLE h).op).hom))
    exact (congrArg (fun z => a i • z) h1).trans ((Hom.app_smul (b ⟨i⟩) (a i) _).symm.trans
      (congrArg ((b ⟨i⟩).app V) (mul_one (a i))))
  exact ⟨M, _, _, _, he.isFrame_dualFrame, he.det, he.tmul he⟩

/-- A member of a frame is not zero where `1 ≠ 0`. -/
theorem frame_ne_zero {M : X.Modules} {U : X.Opens} {e : Fin 1 → Γ(M, U)} (he : IsFrame M e)
    (h : (1 : Γ(X, U)) ≠ 0) : e 0 ≠ 0 := fun h0 => h <| by
  refine congrFun ((he U le_rfl).1 (a₁ := fun _ => 1) (a₂ := fun _ => 0) ?_) 0
  simp [frameMap, h0]

/-- An isomorphism takes a frame to a frame. -/
theorem isFrame_of_iso {M N : X.Modules} (φ : M ≅ N) {U : X.Opens} {n : ℕ}
    {e : Fin n → Γ(M, U)} (he : IsFrame M e) : IsFrame N fun i => φ.hom.app U (e i) := by
  intro V h
  have hcomb : (frameMap N (fun i => φ.hom.app U (e i)) h) =
      (fun m => φ.hom.app V m) ∘ frameMap M e h := by
    funext a
    simp only [frameMap, Function.comp_apply, map_sum, Hom.app_smul]
    refine Finset.sum_congr rfl fun i _ => congrArg (a i • ·) ?_
    exact (ConcreteCategory.congr_hom (φ.hom.mapPresheaf.naturality (homOfLE h).op) (e i)).symm
  rw [hcomb]
  refine Function.Bijective.comp ?_ (he V h)
  exact Function.bijective_iff_has_inverse.2 ⟨fun m => φ.inv.app V m,
    fun m => congrArg (fun ψ : M ⟶ M => ψ.app V m) φ.hom_inv_id,
    fun m => congrArg (fun ψ : N ⟶ N => ψ.app V m) φ.inv_hom_id⟩

/-- The pullback of the frame `1` is a frame of the pullback. -/
theorem isFrame_pullbackSec_one (g : X ⟶ Y) (U : Y.Opens) :
    IsFrame ((pullback g).obj (structureModule Y)) fun _ : Fin 1 =>
      pullbackSec g (structureModule Y) U (1 : Γ(Y, U)) := by
  have h := isFrame_of_iso (pullbackUnitIso g).symm (isFrame_one (g ⁻¹ᵁ U))
  have e : (pullbackUnitIso g).inv.app (g ⁻¹ᵁ U)
      (show Γ(structureModule X, g ⁻¹ᵁ U) from (1 : Γ(X, g ⁻¹ᵁ U))) =
      pullbackSec g (structureModule Y) U (1 : Γ(Y, U)) := by
    have h1 : (pullbackUnitIso g).hom.app (g ⁻¹ᵁ U)
        (pullbackSec g (structureModule Y) U (1 : Γ(Y, U))) =
        (show Γ(structureModule X, g ⁻¹ᵁ U) from (1 : Γ(X, g ⁻¹ᵁ U))) :=
      (unitPullback_app g (1 : Γ(Y, U))).trans (map_one (g.app U).hom)
    rw [← h1]
    exact congrArg (fun ψ : (pullback g).obj (structureModule Y) ⟶ _ =>
      ψ.app (g ⁻¹ᵁ U) (pullbackSec g (structureModule Y) U (1 : Γ(Y, U))))
      (pullbackUnitIso g).hom_inv_id
  exact (funext fun _ : Fin 1 => e) ▸ h

/-- The rational numbers as a scheme. -/
abbrev specRat : Scheme.{0} := Spec (CommRingCat.of ℚ)

theorem one_ne_zero_specRat : (1 : Γ(specRat, ⊤)) ≠ 0 := fun h =>
  one_ne_zero (((map_one _).symm.trans
    (congrArg (Scheme.ΓSpecIso (CommRingCat.of ℚ)).hom h)).trans (map_zero _))

/-- The comparison of tensor products is not zero: it takes `1 ⊗ 1` to a frame. -/
theorem tensorPullback_ne_zero :
    tensorPullback (𝟙 (Spec (CommRingCat.of ℚ))) (structureModule (Spec (CommRingCat.of ℚ))) (structureModule (Spec (CommRingCat.of ℚ))) ≠ 0 := by
  intro h
  have hf := (isFrame_pullbackSec_one (𝟙 specRat) ⊤).tmul
    (isFrame_pullbackSec_one (𝟙 specRat) ⊤)
  have h0 := tensorPullback_app (𝟙 specRat) (structureModule specRat) (structureModule specRat)
    (U := ⊤) (1 : Γ(specRat, ⊤)) (1 : Γ(specRat, ⊤))
  rw [h] at h0
  have ht : tmul (pullbackSec (𝟙 specRat) (structureModule specRat) ⊤ (1 : Γ(specRat, ⊤)))
      (pullbackSec (𝟙 specRat) (structureModule specRat) ⊤ (1 : Γ(specRat, ⊤))) = 0 := h0.symm
  refine one_ne_zero_specRat (congrFun ((hf _ le_rfl).1 (a₁ := fun _ => 1) (a₂ := fun _ => 0) ?_)
    (0, 0))
  refine Finset.sum_congr rfl fun p _ => ?_
  refine (congrArg ((1 : Γ(specRat, _)) • ·) ((congrArg _ ht).trans (map_zero _))).trans ?_
  exact (smul_zero _).trans (zero_smul _ _).symm

/-- The comparison of determinants is not zero. -/
theorem detPullback_ne_zero :
    detPullback (𝟙 (Spec (CommRingCat.of ℚ))) (structureModule (Spec (CommRingCat.of ℚ))) 1 ≠ 0 := by
  intro h
  have h0 := detPullback_app (𝟙 specRat) (structureModule specRat) (U := ⊤)
    fun _ : Fin 1 => (show Γ(structureModule specRat, ⊤) from (1 : Γ(specRat, ⊤)))
  rw [h] at h0
  exact frame_ne_zero (isFrame_pullbackSec_one (𝟙 specRat) ⊤).det one_ne_zero_specRat h0.symm

/-- The comparison of duals is not zero. -/
theorem dualPullback_ne_zero :
    dualPullback (𝟙 (Spec (CommRingCat.of ℚ))) (structureModule (Spec (CommRingCat.of ℚ))) ≠ 0 := by
  intro h
  have h0 := dualPullback_app (𝟙 specRat) (structureModule specRat)
    ((isFrame_one (⊤ : specRat.Opens)).dualFrame 0) (1 : Γ(specRat, ⊤))
  rw [h] at h0
  have h1 := (isFrame_one (⊤ : specRat.Opens)).dualFrame_apply 0 0 ⟨⊤, le_rfl⟩
  rw [if_pos rfl] at h1
  have hid : sectionRes (structureModule specRat) (le_refl (⊤ : specRat.Opens))
      (1 : Γ(specRat, ⊤)) = (1 : Γ(specRat, ⊤)) :=
    ConcreteCategory.congr_hom ((structureModule specRat).presheaf.map_id (op ⊤)) _
  rw [hid] at h1
  rw [h1] at h0
  exact one_ne_zero_specRat ((map_one (Scheme.Hom.app (𝟙 specRat) ⊤).hom).symm.trans h0.symm)

/-- The empty tensor power is not zero. -/
theorem exists_ne_zero_tensorPower :
    ∃ s : Γ(tensorPower (structureModule (Spec (CommRingCat.of ℚ))) 0, ⊤), s ≠ 0 :=
  ⟨(1 : Γ(specRat, ⊤)), one_ne_zero_specRat⟩

/-- For vector bundles the three comparisons with pullback are isomorphisms. -/
theorem isIso_pullback_comparisons (g : X ⟶ Y) {M N : Y.Modules} (hM : M.IsVectorBundle)
    (hN : N.IsVectorBundle) (r : ℕ) :
    IsIso (tensorPullback g M N) ∧ IsIso (dualPullback g M) ∧ IsIso (detPullback g M r) :=
  ⟨hM.isIso_tensorPullback g hN, hM.isIso_dualPullback g, hM.isIso_detPullback g r⟩

/-- The dual and the exterior powers of a vector bundle are vector bundles. -/
theorem isVectorBundle_dual_det {M : X.Modules} (hM : M.IsVectorBundle) (r : ℕ) :
    (dual M).IsVectorBundle ∧ (det M r).IsVectorBundle :=
  ⟨hM.dual, hM.det r⟩

/-- The transpose of the identity is not zero: it keeps the functional `1`. -/
theorem dualMap_id_ne_zero :
    dualMap (𝟙 (structureModule (Spec (CommRingCat.of ℚ)))) ≠ 0 := by
  intro h
  let φ : functionals (structureModule specRat) ⊤ := (isFrame_one (⊤ : specRat.Opens)).dualFrame 0
  have h0 := dualMap_app (𝟙 (structureModule specRat)) φ (1 : Γ(specRat, ⊤))
  rw [h] at h0
  have h1 := (isFrame_one (⊤ : specRat.Opens)).dualFrame_apply 0 0 ⟨⊤, le_rfl⟩
  have hid : sectionRes (structureModule specRat) (le_refl (⊤ : specRat.Opens))
      (1 : Γ(specRat, ⊤)) = (1 : Γ(specRat, ⊤)) :=
    ConcreteCategory.congr_hom ((structureModule specRat).presheaf.map_id (op ⊤)) _
  rw [if_pos rfl, hid] at h1
  exact one_ne_zero_specRat (h1.symm.trans h0.symm)

/-- `g^*(1 ⊗ 1)` goes to `g^*1 ⊗ g^*1`, with no sign. -/
theorem tensorPullback_app_one :
    (tensorPullback (𝟙 specRat) (structureModule specRat) (structureModule specRat)).app
        ((𝟙 specRat : specRat ⟶ specRat) ⁻¹ᵁ ⊤)
        (pullbackSec (𝟙 specRat) (tensorObj (structureModule specRat) (structureModule specRat)) ⊤
          (tmul (show Γ(structureModule specRat, ⊤) from (1 : Γ(specRat, ⊤)))
            (show Γ(structureModule specRat, ⊤) from (1 : Γ(specRat, ⊤))))) =
      tmul (pullbackSec (𝟙 specRat) (structureModule specRat) ⊤ (1 : Γ(specRat, ⊤)))
        (pullbackSec (𝟙 specRat) (structureModule specRat) ⊤ (1 : Γ(specRat, ⊤))) :=
  tensorPullback_app _ _ _ _ _

/-- The pullback keeps the order of the factors of a wedge of two sections. -/
theorem detPullback_app_pair :
    ∀ (M : specRat.Modules) (m : Fin 2 → Γ(M, ⊤)),
      (detPullback (𝟙 specRat) M 2).app ((𝟙 specRat : specRat ⟶ specRat) ⁻¹ᵁ ⊤)
          (pullbackSec (𝟙 specRat) (det M 2) ⊤ (wedge (exteriorPower.ιMulti Γ(specRat, ⊤) 2 m))) =
        wedge (exteriorPower.ιMulti Γ(specRat, (𝟙 specRat : specRat ⟶ specRat) ⁻¹ᵁ ⊤) 2
          fun j => pullbackSec (𝟙 specRat) M ⊤ (m j)) :=
  fun M m => detPullback_app _ M m

/-- A pulled back functional takes the pulled back value, with no sign. -/
theorem dualPullback_app_point :
    ∀ (φ : functionals (structureModule specRat) ⊤) (m : Γ(structureModule specRat, ⊤)),
      ((dualPullback (𝟙 specRat) (structureModule specRat)).app
          ((𝟙 specRat : specRat ⟶ specRat) ⁻¹ᵁ ⊤)
          (pullbackSec (𝟙 specRat) (dual (structureModule specRat)) ⊤ φ) :
          functionals ((pullback (𝟙 specRat)).obj (structureModule specRat))
            ((𝟙 specRat : specRat ⟶ specRat) ⁻¹ᵁ ⊤)).1 ⟨_, le_rfl⟩
          (pullbackSec (𝟙 specRat) (structureModule specRat) ⊤ m) =
        (𝟙 specRat : specRat ⟶ specRat).app ⊤ (φ.1 ⟨⊤, le_rfl⟩ m) :=
  fun φ m => dualPullback_app _ _ φ m

/-- The first tensor power of a module is the module. -/
theorem tensorPower_one : ∀ (X : Scheme.{0}) (M : X.Modules), Nonempty (tensorPower M 1 ≅ M) :=
  fun X M => ⟨(_root_.PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).mapIso
      (MonoidalCategory.leftUnitor (C := Presheaves X) M.val) ≪≫
    (asIso (_root_.PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).counit).app M⟩

/-- **The tensor square of a free module of rank two is free on the four products.** -/
theorem isFrame_tensorPower_two {X : Scheme.{u}} {M : X.Modules} {U : X.Opens}
    {e : Fin 2 → Γ(M, U)} (he : IsFrame M e) :
    IsFrame (tensorPower M 2) fun p : (Fin 1 × Fin 2) × Fin 2 =>
      tmul (M := tensorPower M 1)
        (tmul (show Γ(structureModule X, U) from (1 : Γ(X, U))) (e p.1.2)) (e p.2) := by
  have h1 := (isFrame_one U).tmul he
  exact h1.tmul he

end AlgebraicGeometry.Scheme.Modules.VectorBundleSanity

end
