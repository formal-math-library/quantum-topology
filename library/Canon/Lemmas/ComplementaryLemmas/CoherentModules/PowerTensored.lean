import Canon.InfinityCat.LeftTensored
import Canon.Lemmas.ComplementaryLemmas.CoherentModules.Power
import Canon.Lemmas.InfinityCat.CoCartesianPreserveLifts
import Canon.Lemmas.InfinityCat.CommutativeModuleRestriction
import Canon.Lemmas.InfinityCat.ModuleCategory.SectionEquivalence
import Canon.Lemmas.SSet.KanHomotopy
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products

/-!
# Families of diagrams in monoidal and in tensored infinity-categories

The families of diagrams of a fixed shape `K` in a monoidal infinity-category, in the sense of
coCartesian fibrations over the simplex category, form a monoidal infinity-category, and those in an
infinity-category tensored over it form one that is tensored over the former.

## Main results

* `ComplementaryLemmas.CoherentModules.isDeltaMonoidal_powerProj`: the monoidal infinity-category.
* `ComplementaryLemmas.CoherentModules.isLeftTensored_powerMap`: the tensored infinity-category.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat

namespace ComplementaryLemmas

namespace CoherentModules

open MonoidalClosed (curry uncurry)

variable (K : SSet.{u}) {A M X S : SSet.{u}}

/-- The base is an infinity-category. -/
instance quasicategory_nDelta (n : ℕ) : Quasicategory (NDelta.{u} n) :=
  inferInstanceAs (Quasicategory (nerve (DeltaN.{u} n)ᵒᵖ))

/-- Diagrams in a monoidal infinity-category form a monoidal infinity-category. -/
theorem isDeltaMonoidal_powerProj {p : A ⟶ NDelta.{u} 1} (hp : IsDeltaMonoidal 1 p) :
    IsDeltaMonoidal 1 (powerProj K p) := by
  have := hp.isCoCartesianFibration.1
  refine ⟨isCoCartesianFibration_powerProj K p hp.isCoCartesianFibration, fun I => ?_⟩
  obtain ⟨F, hF, hE⟩ := hp.segal I
  refine exists_isAssociatedFunctor_of_isPullback (isPullback_power K p)
    (c := fun _ => NDelta.corolla 1) (NDelta.cellEdge I)
    (fun i => (fibreIhomIso K p _).hom ≫ (ihom K).map (F i) ≫ (fibreIhomIso K p _).inv)
    (fun i => (hF i).ihom_map K) ?_
  have key : (Pi.lift fun i => (fibreIhomIso K p (NDelta.pt I)).hom ≫ (ihom K).map (F i) ≫
      (fibreIhomIso K p (NDelta.corolla 1)).inv) =
      (fibreIhomIso K p (NDelta.pt I)).hom ≫ (ihom K).map (Pi.lift F) ≫
        (PreservesProduct.iso (ihom K) (fun _ => (deltaUnderlying 1 p : SSet.{u})) ≪≫
          Limits.Pi.mapIso fun _ => (fibreIhomIso K p (NDelta.corolla 1)).symm).hom := by
    apply Pi.hom_ext
    intro i
    simp
  rw [key]
  exact (hE.ihom_map K).iso_comp_iso _ _

variable {K} in
/-- Every edge of the base out of the image of a diagram has a lift with coCartesian values. -/
theorem exists_powerMk_lift {p : X ⟶ S} (hp : IsCoCartesianFibration p) (x : (power K p) _⦋0⦌)
    (f : S _⦋1⦌) (hf : S.δ 1 f = (powerProj K p).app _ x) :
    ∃ (H : K ⊗ Δ[1] ⟶ X) (h : H ≫ p = snd K Δ[1] ≫ SSet.yonedaEquiv.symm f),
      (power K p).δ 1 (SSet.yonedaEquiv (powerMk H _ h)) = x ∧
        ∀ k : K _⦋0⦌, IsCoCartesianEdge p
          (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ H)) := by
  obtain ⟨φ, hφ, hx⟩ := exists_powerMk (SSet.yonedaEquiv.symm x)
  have hσ : SSet.yonedaEquiv.symm x ≫ powerProj K p =
      stdSimplex.δ 1 ≫ SSet.yonedaEquiv.symm f := by
    rw [yonedaEquiv_symm_comp, ← hf, stdSimplex.δ_comp_yonedaEquiv_symm]
  let a : K ⟶ X := lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ φ
  have ha : fst K Δ[0] ≫ a = φ := by
    rw [← Category.assoc, show fst K Δ[0] ≫ lift (𝟙 K)
      (SSet.const (stdSimplex.obj₀Equiv.symm 0)) = 𝟙 _ from
        CartesianMonoidalCategory.hom_ext _ _ (by simp)
          (stdSimplex.isTerminalObj₀.hom_ext _ _), Category.id_comp]
  obtain ⟨H, hH, hH₀, hHc⟩ := hp.exists_coCartesian_homotopy a
    (snd K Δ[1] ≫ SSet.yonedaEquiv.symm f) (by
      rw [show a ≫ p = _ from Category.assoc _ _ _, hφ, hσ, KanHomotopy.ι₀_eq, Category.assoc]
      simp only [lift_snd_assoc, whiskerLeft_snd_assoc]
      rfl)
  refine ⟨H, hH, ?_, hHc⟩
  rw [← stdSimplex.yonedaEquiv_δ_comp, comp_powerMk, ← Equiv.eq_symm_apply, ← hx]
  refine powerMk_congr ?_ hσ.symm _ _
  rw [KanHomotopy.whiskerLeft_δ_one, Category.assoc, hH₀, ha]

section Tensored

variable {p : A ⟶ NDelta.{u} 1} {r : M ⟶ A}

/-- Postcomposition preserves coCartesian edges. -/
theorem isCoCartesianEdge_powerMap {Y Z : SSet.{u}} {p : Y ⟶ NDelta.{u} 1} {q : Z ⟶ NDelta.{u} 1}
    (hp : IsCoCartesianFibration p) (hq : IsCoCartesianFibration q) (F : Y ⟶ Z) (hF : F ≫ q = p)
    (hFc : ∀ e : Y _⦋1⦌, IsCoCartesianEdge p e → IsCoCartesianEdge q (F.app _ e))
    (e : (power K p) _⦋1⦌) (he : IsCoCartesianEdge (powerProj K p) e) :
    IsCoCartesianEdge (powerProj K q) ((powerMap K F hF).app _ e) := by
  obtain ⟨H, h, hsrc, hHc⟩ := exists_powerMk_lift hp ((power K p).δ 1 e) ((powerProj K p).app _ e)
    (δ_naturality_apply _ _ _).symm
  refine isCoCartesianEdge_app_of_same_source
    (p := (show power K p ⟶ nerve (DeltaN.{u} 1)ᵒᵖ from powerProj K p))
    (q := (show power K q ⟶ nerve (DeltaN.{u} 1)ᵒᵖ from powerProj K q))
    (isCoCartesianFibration_powerProj K p hp) (isCoCartesianFibration_powerProj K q hq).1 he
    (isCoCartesianEdge_powerMk hp.1 H _ h hHc) hsrc.symm ?_ ?_
  · exact (SSet.yonedaEquiv_comp _ _).symm.trans ((congrArg SSet.yonedaEquiv
      (powerMk_proj H _ h)).trans (Equiv.apply_symm_apply _ _))
  · refine cast (congrArg (IsCoCartesianEdge (powerProj K q)) ?_)
      (isCoCartesianEdge_powerMk hq.1 (H ≫ F) (SSet.yonedaEquiv.symm ((powerProj K p).app _ e))
        (by rw [Category.assoc, hF, h]) fun k => ?_)
    · rw [← SSet.yonedaEquiv_comp, powerMk_map]
    · rw [← Category.assoc, SSet.yonedaEquiv_comp]
      exact hFc _ (hHc k)

/-- The square of postcomposition with a map over the base. -/
theorem isPullback_powerMap {Y Z S : SSet.{u}} {p : Y ⟶ S} {q : Z ⟶ S} (F : Y ⟶ Z)
    (hF : F ≫ q = p) :
    IsPullback (powerFun K p) (powerMap K F hF) ((ihom K).map F) (powerFun K q) := by
  refine IsPullback.of_bot ?_ (powerMap_fun F hF).symm (isPullback_power K q)
  rw [powerMap_proj, ← (ihom K).map_comp, hF]
  exact isPullback_power K p

/-- The fibre of the families of diagrams is the simplicial set of maps to the fibre. -/
noncomputable def powerFibreIso {X S : SSet.{u}} (p : X ⟶ S) (s : S _⦋0⦌) :
    (fibre (powerProj K p) s : SSet.{u}) ≅ (ihom K).obj (fibre p s : SSet.{u}) :=
  fibreIsoOfIsPullback (isPullback_power K p) s ≪≫ fibreIhomIso K p s

/-- The inclusion of the fibre of the families of diagrams. -/
theorem powerFibreIso_hom_map_ι {X S : SSet.{u}} (p : X ⟶ S) (s : S _⦋0⦌) :
    (powerFibreIso K p s).hom ≫ (ihom K).map (fibre p s).ι =
      (fibre (powerProj K p) s).ι ≫ powerFun K p := by
  rw [← fibreIhomIso_inv_ι, powerFibreIso, Iso.trans_hom, Category.assoc,
    Iso.hom_inv_id_assoc, fibreIsoOfIsPullback_hom_ι]

/-- The map of fibres given by postcomposition. -/
theorem fibreMap_powerMap {Y Z S : SSet.{u}} {p : Y ⟶ S} {q : Z ⟶ S} (F : Y ⟶ Z)
    (hF : F ≫ q = p) (s : S _⦋0⦌) :
    fibreMap (powerMap K F hF) (powerMap_proj F hF) s ≫ (powerFibreIso K q s).hom =
      (powerFibreIso K p s).hom ≫ (ihom K).map (fibreMap F hF s) := by
  have hι : fibreMap F hF s ≫ (fibre q s).ι = (fibre p s).ι ≫ F := Subcomplex.lift_ι _ _
  have : Mono ((ihom K).map (fibre q s).ι) := inferInstance
  rw [← cancel_mono ((ihom K).map (fibre q s).ι), Category.assoc, powerFibreIso_hom_map_ι,
    Category.assoc, ← (ihom K).map_comp, hι, (ihom K).map_comp, ← Category.assoc,
    ← Category.assoc (powerFibreIso K p s).hom, powerFibreIso_hom_map_ι, fibreMap,
    Subcomplex.lift_ι, Category.assoc, powerMap_fun, Category.assoc]

/-- Diagrams in a left-tensored infinity-category are left tensored. -/
theorem isLeftTensored_powerMap (h : IsLeftTensored p r) :
    IsLeftTensored (powerProj K p) (powerMap K r rfl) where
  isDeltaMonoidal := isDeltaMonoidal_powerProj K h.isDeltaMonoidal
  isIsofibration := by
    have : Quasicategory (power K p) :=
      have := (isDeltaMonoidal_powerProj K h.isDeltaMonoidal).isCoCartesianFibration.1
      quasicategory_of_innerFibration (powerProj K p)
    exact (h.isIsofibration.ihom_map K).of_isPullback (isPullback_powerMap K r rfl)
  isCoCartesianFibration := by
    rw [powerMap_proj]
    exact isCoCartesianFibration_powerProj K _ h.isCoCartesianFibration
  isCoCartesianEdge_map := fun e he => by
    rw [powerMap_proj] at he
    exact isCoCartesianEdge_powerMap K h.isCoCartesianFibration
      h.isDeltaMonoidal.isCoCartesianFibration r rfl h.isCoCartesianEdge_map e he
  segal := fun n => by
    obtain ⟨F, hF, hE⟩ := h.segal n
    have := h.isCoCartesianFibration.1
    have key : ∀ (q : power K (r ≫ p) ⟶ NDelta.{u} 1) (hq : powerMap K r rfl ≫ powerProj K p = q),
        (∃ F : (fibre q (NDelta.pt fun _ => ⦋n⦌) : SSet.{u}) ⟶ fibre q (NDelta.pt fun _ => ⦋0⦌),
          IsAssociatedFunctor q (NDelta.lastVertexEdge n) F ∧
            IsEquivalence (lift (fibreMap (powerMap K r rfl) hq (NDelta.pt fun _ => ⦋n⦌)) F)) →
        ∃ F : (fibre (powerMap K r rfl ≫ powerProj K p) (NDelta.pt fun _ => ⦋n⦌) : SSet.{u}) ⟶
          tensoredUnderlying (powerProj K p) (powerMap K r rfl),
          IsAssociatedFunctor (powerMap K r rfl ≫ powerProj K p) (NDelta.lastVertexEdge n) F ∧
            IsEquivalence (lift (fibreMap (powerMap K r rfl) rfl (NDelta.pt fun _ => ⦋n⦌)) F) := by
      rintro _ rfl h
      exact h
    refine key _ (powerMap_proj r rfl) ⟨(powerFibreIso K (r ≫ p) _).hom ≫ (ihom K).map F ≫
      (powerFibreIso K (r ≫ p) _).inv, ?_, ?_⟩
    · have := (hF.ihom_map K).of_isPullback (isPullback_power K (r ≫ p))
      simpa [powerFibreIso] using this
    · let e : (ihom K).obj ((fibre p (NDelta.pt fun _ => ⦋n⦌) : SSet.{u}) ⊗
          (tensoredUnderlying p r : SSet.{u})) ≅
          (fibre (powerProj K p) (NDelta.pt fun _ => ⦋n⦌) : SSet.{u}) ⊗
            (fibre (powerProj K (r ≫ p)) (NDelta.pt fun _ => ⦋0⦌) : SSet.{u}) :=
        asIso (prodComparison (ihom K) _ _) ≪≫
          ((powerFibreIso K p _).symm ⊗ᵢ (powerFibreIso K (r ≫ p) _).symm)
      have he : lift (fibreMap (powerMap K r rfl) (powerMap_proj r rfl)
            (NDelta.pt fun _ : Fin 1 => ⦋n⦌))
          ((powerFibreIso K (r ≫ p) _).hom ≫ (ihom K).map F ≫ (powerFibreIso K (r ≫ p) _).inv) =
          (powerFibreIso K (r ≫ p) _).hom ≫
            (ihom K).map (lift (fibreMap r rfl (NDelta.pt fun _ : Fin 1 => ⦋n⦌)) F) ≫ e.hom := by
        apply CartesianMonoidalCategory.hom_ext
        · rw [lift_fst, ← cancel_mono (powerFibreIso K p _).hom, fibreMap_powerMap]
          simp [e, ← (ihom K).map_comp]
        · have hs : (ihom K).map F = (ihom K).map (lift (fibreMap r rfl
              (NDelta.pt fun _ : Fin 1 => ⦋n⦌)) F) ≫ (ihom K).map (snd _ _) := by
            rw [← (ihom K).map_comp, lift_snd]
          rw [lift_snd, hs]
          simp [e]
      exact he ▸ (hE.ihom_map K).iso_comp_iso _ _

end Tensored

end CoherentModules

end ComplementaryLemmas
