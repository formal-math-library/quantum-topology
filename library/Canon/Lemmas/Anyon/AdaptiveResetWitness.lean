/-
The reset of four anyons `ε` of `SU(2)₄` of total charge `1`.
-/
import Canon.Lemmas.Anyon.AdaptiveReset
import Canon.Lemmas.Anyon.ChargeProjection
import Canon.Lemmas.Anyon.FusionTreeBasis
import Canon.Lemmas.Anyon.FusionTreeWitness
import Canon.Lemmas.FusionMat.HomCount

/-!
# A reset with two outcomes in `SU(2)₄`

The states of four anyons `ε` of total charge `1` form a plane, in which the first pair has
charge `1` or `y`. Measuring that pair gives either outcome, and the correction depends on it:
the constant map of the plane to any fusion-tree state in it is implementable.

## Main results

* `Anyon.adjacentProj_pairState`: a pair of definite charge under its measurement.
* `FSymbol.SU2Four.Model.finrank_hom_unit_four`: the plane of states of total charge `1`.
* `FSymbol.SU2Four.Model.exists_reset`: the two outcomes and the implementable reset.
-/

universe v u

open CategoryTheory MonoidalCategory TensorCat DaggerCategory

namespace Anyon

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [IsFusion ℂ C] [DaggerCategory C] [IsCStarFusion C]

/-- The measurement of a first pair of simple charge `a` gives `a`, and no other charge. -/
theorem adjacentProj_pairState (a x y b : C) [Simple a] (l : List C) {t : C} (w : t ⟶ a ⊗ b)
    (f : a ⟶ x ⊗ y) (g : b ⟶ chargeTensor l) :
    (w ≫ (f ⊗ₘ g) ≫ (α_ x y (chargeTensor l)).hom) ≫
        adjacentProj (SimpleClass.mk a) 0 (x :: y :: l) =
        w ≫ (f ⊗ₘ g) ≫ (α_ x y (chargeTensor l)).hom ∧
      ∀ c, c ≠ SimpleClass.mk a → (w ≫ (f ⊗ₘ g) ≫ (α_ x y (chargeTensor l)).hom) ≫
        adjacentProj c 0 (x :: y :: l) = 0 := by
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  have h : ∀ c, (w ≫ (f ⊗ₘ g) ≫ (α_ x y (chargeTensor l)).hom) ≫
      adjacentProj c 0 (x :: y :: l) =
      w ≫ ((f ≫ chargeProj c (x ⊗ y)) ⊗ₘ g) ≫ (α_ x y (chargeTensor l)).hom := fun c => by
    change (w ≫ (f ⊗ₘ g) ≫ (α_ x y (chargeTensor l)).hom) ≫ (α_ x y (chargeTensor l)).inv ≫
      chargeProj c (x ⊗ y) ▷ chargeTensor l ≫ (α_ x y (chargeTensor l)).hom = _
    simp only [Category.assoc, Iso.hom_inv_id_assoc, ← tensorHom_id,
      tensorHom_comp_tensorHom_assoc, Category.comp_id]
  obtain ⟨e⟩ := SimpleClass.nonempty_out_mk_iso a
  refine ⟨by rw [h, comp_chargeProj_mk], fun c hc => ?_⟩
  have h0 : f ≫ chargeProj c (x ⊗ y) = 0 := (cancel_epi e.hom).1 (by
    rw [← Category.assoc, comp_chargeProj_of_ne hc.symm, Limits.comp_zero])
  rw [h, h0, MonoidalPreadditive.zero_tensor, Limits.zero_comp, Limits.comp_zero]
  rfl

end Anyon

namespace FSymbol.SU2Four.Model
open Anyon

attribute [local instance] isCStarFusion simple_realization_X

/-- A unit state of four anyons `ε` of total charge `1` whose first pair has the charge `a`. -/
private theorem exists_pairState (a : Fin 5) (hN₁ : fusion 1 1 a) (hN₂ : fusion a a 0) :
    ∃ v : 𝟙_ Model ⟶ chargeTensor (List.replicate 4 (realization.X 1)), IsUnitState v ∧
      v ≫ adjacentProj (SimpleClass.mk (realization.X a)) 0
        (List.replicate 4 (realization.X 1)) = v ∧
      ∀ c, c ≠ SimpleClass.mk (realization.X a) →
        v ≫ adjacentProj c 0 (List.replicate 4 (realization.X 1)) = 0 := by
  let x := realization.X 1
  let g : realization.X a ⟶ chargeTensor (List.replicate 2 x) :=
    realization.v 1 1 a ≫ x ◁ (ρ_ x).inv
  let v₀ : realization.X 0 ⟶ x ⊗ (x ⊗ chargeTensor (List.replicate 2 x)) :=
    realization.v a a 0 ≫ (realization.v 1 1 a ⊗ₘ g) ≫ (α_ x x _).hom
  have hg : g ≫ x ◁ (ρ_ x).hom ≫ realization.w 1 1 a = 𝟙 _ :=
    (Category.assoc _ _ _).trans ((congrArg (realization.v 1 1 a ≫ ·)
      (whiskerLeft_inv_hom_assoc _ _ _)).trans (realization.v_w _ _ _ hN₁))
  have hne : v₀ ≠ 0 := by
    intro h0
    have h := congrArg (fun e => e ≫ (α_ x x (chargeTensor (List.replicate 2 x))).inv ≫
      (realization.w 1 1 a ⊗ₘ (x ◁ (ρ_ x).hom ≫ realization.w 1 1 a)) ≫ realization.w a a 0) h0
    simp only [v₀, Category.assoc, Iso.hom_inv_id_assoc, Limits.zero_comp] at h
    rw [tensorHom_comp_tensorHom_assoc, hg, realization.v_w _ _ _ hN₁, id_tensorHom_id,
      Category.id_comp, realization.v_w _ _ _ hN₂] at h
    exact id_nonzero (realization.X 0) h
  have := IsFusion.simple_unit ℂ Model
  obtain ⟨z, -, hiso⟩ := exists_smul_isometry_of_ne_zero hne
  obtain ⟨h₁, h₂⟩ := adjacentProj_pairState (realization.X a) x x _ (List.replicate 2 x)
    (realization.v a a 0) (realization.v 1 1 a) g
  refine ⟨z • v₀, stateNormSq_eq_of_comp_dagger
    (hiso.trans (by rw [Complex.ofReal_one, one_smul]; rfl)), ?_, fun c hc => ?_⟩
  · exact (Linear.smul_comp _ _ _ _ _ _).trans (congrArg (z • ·) h₁)
  · exact (Linear.smul_comp _ _ _ _ _ _).trans ((congrArg (z • ·) (h₂ c hc)).trans (smul_zero (A := realization.X 0 ⟶ x ⊗ x ⊗ chargeTensor (List.replicate 2 x)) z))

/-- Four anyons `ε` of total charge `1` have two independent states. -/
theorem finrank_hom_unit_four :
    Module.finrank ℂ (𝟙_ Model ⟶ chargeTensor (List.replicate 4 (realization.X 1))) = 2 := by
  refine (FusionMat.finrank_unitObj_hom (k := ℂ) (0 : Fin 5) _).trans ?_
  decide +kernel

/-- In `SU(2)₄` four anyons `ε` have two unit states of total charge `1`, with the first pair in
the charges `1` and `y`; every superposition of them may be reset to a fusion-tree state by an
adaptive protocol. -/
theorem exists_reset :
    ∃ (S : Finset (SimpleClass Model))
      (v : S → (𝟙_ Model ⟶ chargeTensor (List.replicate 4 (realization.X 1))))
      (K : Submodule ℂ (TotalState (chargeTensor (List.replicate 4 (realization.X 1)))))
      (φ : K),
      S.card = 2 ∧ (∀ c, IsUnitState (v c)) ∧
      (∀ c : S, v c ≫ adjacentProj c.1 0 (List.replicate 4 (realization.X 1)) = v c) ∧
      (∃ E : TotalState (chargeTensor (List.replicate 0 (realization.X 1))),
        totalNormSq E = 1 ∧
          (∀ c, applyTotal (v c) E ∈ K) ∧
          LinearIndependent ℂ fun c => applyTotal (v c) E) ∧
      IsLineImplementable (realization.X 1) 4 K (fun _ => φ) := by
  classical
  let x := realization.X 1
  let lab : Fin 2 → Fin 5 := ![0, 2]
  have hN : ∀ s, fusion 1 1 (lab s) ∧ fusion (lab s) (lab s) 0 := by decide
  have key := fun s => exists_pairState (lab s) (hN s).1 (hN s).2
  choose w hw₁ hw₂ hw₃ using key
  let cls : Fin 2 → SimpleClass Model := fun s => SimpleClass.mk (realization.X (lab s))
  have hinj : Function.Injective cls := fun s t h => by
    by_contra hst
    exact mk_realization_X_ne (fun e => hst ((by decide : Function.Injective (![0, 2] : Fin 2 → Fin 5)) e)) h
  let S := Finset.univ.image cls
  have hS : ∀ c : S, ∃ s, cls s = c.1 := fun c => by
    obtain ⟨s, -, hs⟩ := Finset.mem_image.1 c.2
    exact ⟨s, hs⟩
  choose idx hidx using hS
  let v : S → (𝟙_ Model ⟶ chargeTensor (List.replicate 4 x)) := fun c => w (idx c)
  have hins : ∀ f : 𝟙_ Model ⟶ chargeTensor (List.replicate 4 x), insertBlock x 0 0 f = f :=
    fun f => (insertBlock_zero x f).trans (Category.comp_id f)
  have hsame : ∀ c : S, v c ≫ adjacentProj c.1 0 (List.replicate 4 x) = v c := fun c => by
    rw [← hidx c]; exact hw₂ _
  have hne : ∀ (c : S) (d : SimpleClass Model), d ≠ c.1 →
      v c ≫ adjacentProj d 0 (List.replicate 4 x) = 0 := fun c d hd => hw₃ _ d (by
    rwa [← hidx c] at hd)
  -- the two states span all states of total charge `1`
  have hu : Simple (𝟙_ Model) := IsFusion.simple_unit ℂ Model
  have horth : ∀ c d, c ≠ d → v c ≫ dagger (v d) = 0 := fun c d hcd => by
    rw [← hsame c, Category.assoc, ← dagger_adjacentProj c.1, ← dagger_comp,
      hne d c.1 (fun h => hcd (Subtype.ext h)), map_zero, Limits.comp_zero]
  have hli : LinearIndependent ℂ v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg c
    have h := congrArg (fun f => f ≫ dagger (v c)) hg
    simp only [Preadditive.sum_comp, Linear.smul_comp, Limits.zero_comp] at h
    rw [Finset.sum_eq_single c (fun d _ hd => by rw [horth d c hd, smul_zero])
      (fun h' => absurd (Finset.mem_univ c) h'),
      show v c ≫ dagger (v c) = 𝟙 _ from comp_dagger_of_isUnitState (hw₁ _)] at h
    exact (smul_eq_zero.1 h).resolve_right (id_nonzero _)
  have hcard : S.card = 2 := by
    rw [Finset.card_image_of_injective _ hinj]; rfl
  have hdim : Module.finrank ℂ (𝟙_ Model ⟶ chargeTensor (List.replicate 4 x)) = 2 := by
    exact finrank_hom_unit_four
  have hspan : Submodule.span ℂ (Set.range v) = ⊤ := by
    have : Module.Finite ℂ (𝟙_ Model ⟶ chargeTensor (List.replicate 4 x)) :=
      Module.finite_of_finrank_eq_succ hdim
    exact hli.span_eq_top_of_card_eq_finrank' (by rw [Fintype.card_coe, hcard, hdim])
  -- a unit state of no anyons
  obtain ⟨e⟩ := nonempty_unit_out_iso (C := Model)
  obtain ⟨z, hz, hiso⟩ := exists_smul_isometry_of_ne_zero (f := e.hom) fun h0 =>
    id_nonzero (𝟙_ Model) (by rw [← e.inv_hom_id, h0, Limits.comp_zero])
  let E : TotalState (chargeTensor (List.replicate 0 x)) :=
    Pi.single (SimpleClass.unit ℂ Model) (z • e.hom)
  have := SimpleClass.finite_of_isFiniteAbelian (k := ℂ) (C := Model)
  have := Fintype.ofFinite (SimpleClass Model)
  have hE₁ : E (SimpleClass.unit ℂ Model) = z • e.hom := Pi.single_eq_same _ _
  have hE₀ : ∀ d, d ≠ SimpleClass.unit ℂ Model → E d = 0 := fun d hd => Pi.single_eq_of_ne hd _
  have hE : totalNormSq E = 1 := by
    rw [totalNormSq_eq_sum, Finset.sum_eq_single (SimpleClass.unit ℂ Model)
      (fun d _ hd => (stateNormSq_eq_zero_iff _).2 (hE₀ d hd))
      (fun h => absurd (Finset.mem_univ _) h)]
    refine stateNormSq_eq_of_comp_dagger ?_
    rw [hE₁, Complex.ofReal_one, one_smul]
    exact hiso
  let L : (𝟙_ Model ⟶ chargeTensor (List.replicate 4 x)) →ₗ[ℂ]
      TotalState (chargeTensor (List.replicate 4 x)) :=
    { toFun := fun f => applyTotal f E
      map_add' := fun f g => funext fun c => Preadditive.comp_add _ _ _ _ f g
      map_smul' := fun r f => funext fun c => Linear.comp_smul _ _ _ _ r f }
  obtain ⟨b, hb, -⟩ := exists_orthonormal_fusionTreeState x (𝟙_ Model) 4
  let φ := b (Fin.cast hdim.symm 0)
  let K := Submodule.span ℂ (Set.range fun c : S => applyTotal (insertBlock x 0 0 (v c)) E)
  have hK : K = Submodule.map L ⊤ := by
    rw [← hspan, Submodule.map_span, ← Set.range_comp]
    refine congrArg (Submodule.span ℂ) (congrArg Set.range (funext fun c => ?_))
    exact congrArg (applyTotal · E) (hins (v c))
  have hmem : applyTotal (insertBlock x 0 0 φ) E ∈ K :=
    (show applyTotal (insertBlock x 0 0 φ) E = L φ from congrArg (applyTotal · E) (hins φ)) ▸
      hK ▸ Submodule.mem_map_of_mem Submodule.mem_top
  refine ⟨S, v, K, ⟨_, hmem⟩, hcard, fun c => hw₁ _, hsame, ⟨E, hE, fun c => ?_, ?_⟩, ?_⟩
  · exact (congrArg (applyTotal · E) (hins (v c))) ▸ Submodule.subset_span ⟨c, rfl⟩
  · refine hli.map' L (LinearMap.ker_eq_bot'.2 fun f hf => ?_)
    have h := congrFun hf (SimpleClass.unit ℂ Model)
    change E _ ≫ f = 0 at h
    rw [hE₁] at h
    replace h : z • (e.hom ≫ f) = 0 := (Linear.smul_comp _ _ _ _ _ _).symm.trans h
    exact (cancel_epi e.hom).1 (((smul_eq_zero.1 h).resolve_left hz).trans Limits.comp_zero.symm)
  · refine isLineImplementable_reset x 0 0 (k := 4) (⟨0, by decide⟩) S v (fun c => hw₁ _) (hb _)
      E hE (fun c => ?_) (fun c d hd => ?_) hmem
    · rw [hins]; exact hsame c
    · rw [hins]; exact hne c d hd

end FSymbol.SU2Four.Model
