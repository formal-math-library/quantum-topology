import Canon.CobordismGeneral.Values.Proofs.CapHalves.Components
import Canon.Other.Proofs.Lemmas.HigherCategory.KanExtensionProperty
import Canon.CobordismGeneral.Values.Proofs.Cap.Transport

/-!
# Chosen components along a homotopy of the base

A homotopy of the maps to the base carries chosen components of one fibre product to the other:
a point lies in them when the lift of the track of its first part, from its second part, ends at a
chosen point.  A map into the first fibre product is an equivalence onto the carried components
when its deformation is one onto those chosen.

## Main definitions

* `CobordismGeneral.Values.homotopyClasses H p U`: the carried components.

## Main results

* `CobordismGeneral.Values.mk_mem_homotopyClasses_iff`: a point is in them exactly when the end
  of any one lift is chosen.
* `CobordismGeneral.Values.exists_isWeakEquivalence_homotopyClasses`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits
  HomotopicalAlgebra
open SSet.modelCategoryQuillen
open Canon (componentsSubcomplex componentsLift)

noncomputable section

namespace CobordismGeneral.Values

variable {MV MW MR ME : SSet.{0}}

/-- The track of a point in the cylinder. -/
def track (a : MW _⦋0⦌) : (MW ⊗ Δ[1] : SSet.{0}) _⦋1⦌ :=
  (MW.σ 0 a, SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{0})))

/-- The track starts at the point at time zero. -/
theorem δ_one_track (a : MW _⦋0⦌) :
    (MW ⊗ Δ[1] : SSet.{0}).δ 1 (track a) = SSet.ι₀.app _ a := by
  refine Prod.ext (SSet.Edge.id a).src_eq ?_
  refine SSet.stdSimplex.ext _ _ fun i ↦ ?_
  fin_cases i
  rfl

/-- The track ends at the point at time one. -/
theorem δ_zero_track (a : MW _⦋0⦌) :
    (MW ⊗ Δ[1] : SSet.{0}).δ 0 (track a) = SSet.ι₁.app _ a := by
  refine Prod.ext (SSet.Edge.id a).tgt_eq ?_
  refine SSet.stdSimplex.ext _ _ fun i ↦ ?_
  fin_cases i
  rfl

variable {w₀ w₁ : MW ⟶ ME} (H : MW ⊗ Δ[1] ⟶ ME) (p : MR ⟶ ME)

/-- **The components carried along a homotopy**: those of points whose second part is joined,
over the track of the first, to that of a chosen point. -/
def homotopyClasses (U : Set (SSet.π₀ (pullback w₁ p : SSet.{0}))) :
    Set (SSet.π₀ (pullback w₀ p : SSet.{0})) :=
  {c | ∃ (y₀ : (pullback w₀ p : SSet.{0}) _⦋0⦌) (y₁ : (pullback w₁ p : SSet.{0}) _⦋0⦌)
      (e : SSet.Edge ((pullback.snd w₀ p).app _ y₀) ((pullback.snd w₁ p).app _ y₁)),
    SSet.π₀.mk y₀ = c ∧ SSet.π₀.mk y₁ ∈ U ∧
      (pullback.fst w₀ p).app _ y₀ = (pullback.fst w₁ p).app _ y₁ ∧
        p.app _ e.edge = H.app _ (track ((pullback.fst w₀ p).app _ y₀))}

variable {H p}

/-- A fibration lifts the track of the first part from the second part. -/
theorem exists_lift_track [Fibration p] (h₀ : SSet.ι₀ ≫ H = w₀) (h₁ : SSet.ι₁ ≫ H = w₁)
    (y₀ : (pullback w₀ p : SSet.{0}) _⦋0⦌) :
    ∃ (y₁ : (pullback w₁ p : SSet.{0}) _⦋0⦌)
      (e : SSet.Edge ((pullback.snd w₀ p).app _ y₀) ((pullback.snd w₁ p).app _ y₁)),
      (pullback.fst w₀ p).app _ y₀ = (pullback.fst w₁ p).app _ y₁ ∧
        p.app _ e.edge = H.app _ (track ((pullback.fst w₀ p).app _ y₀)) := by
  set a := (pullback.fst w₀ p).app _ y₀
  obtain ⟨e, he, hpe⟩ := Canon.exists_lift_edge p ((pullback.snd w₀ p).app _ y₀) 1
    (H.app _ (track a)) (by
      rw [← SSet.δ_naturality_apply, δ_one_track, ← NatTrans.comp_app_apply, h₀,
        ← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply, pullback.condition])
  have hend : w₁.app _ a = p.app _ (MR.δ 0 e) := by
    rw [SSet.δ_naturality_apply, hpe, ← SSet.δ_naturality_apply, δ_zero_track,
      ← h₁, NatTrans.comp_app_apply]
  let q : (Δ[0] : SSet.{0}) ⟶ pullback w₁ p :=
    pullback.lift (SSet.yonedaEquiv.symm a) (SSet.yonedaEquiv.symm (MR.δ 0 e))
      (SSet.yonedaEquiv.injective (by
        rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
          Equiv.apply_symm_apply, hend]))
  have hfst : (pullback.fst w₁ p).app _ (SSet.yonedaEquiv q) = a := by
    rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, Equiv.apply_symm_apply]
  have hsnd : (pullback.snd w₁ p).app _ (SSet.yonedaEquiv q) = MR.δ 0 e := by
    rw [← SSet.yonedaEquiv_comp, pullback.lift_snd, Equiv.apply_symm_apply]
  exact ⟨_, SSet.Edge.mk e he hsnd.symm, hfst.symm, hpe⟩

/-- The comparison of the fibre products with that over a Kan model of the cylinder. -/
theorem exists_cylinderPairs [SSet.KanComplex MW] [SSet.KanComplex ME] [Fibration p]
    (h₀ : SSet.ι₀ ≫ H = w₀) (h₁ : SSet.ι₁ ≫ H = w₁) :
    ∃ (P : SSet.{0}) (_ : SSet.KanComplex P) (φ₀ : pullback w₀ p ⟶ P) (φ₁ : pullback w₁ p ⟶ P)
      (θ : ∀ {V : SSet.{0}} (s : V ⟶ MW) (G : V ⊗ Δ[1] ⟶ MR),
        G ≫ p = s ▷ _ ≫ H → (V ⊗ Δ[1] ⟶ P)),
      Canon.IsWeakEquivalence φ₀ ∧ Canon.IsWeakEquivalence φ₁ ∧
      (∀ {V : SSet.{0}} (s : V ⟶ MW) (G : V ⊗ Δ[1] ⟶ MR) (hG : G ≫ p = s ▷ _ ≫ H)
        (hs₀ : s ≫ w₀ = (SSet.ι₀ ≫ G) ≫ p) (hs₁ : s ≫ w₁ = (SSet.ι₁ ≫ G) ≫ p),
        SSet.ι₀ ≫ θ s G hG = pullback.lift s (SSet.ι₀ ≫ G) hs₀ ≫ φ₀ ∧
          SSet.ι₁ ≫ θ s G hG = pullback.lift s (SSet.ι₁ ≫ G) hs₁ ≫ φ₁) ∧
      ∀ (y₀ : (pullback w₀ p : SSet.{0}) _⦋0⦌) (y₁ : (pullback w₁ p : SSet.{0}) _⦋0⦌)
        (e : SSet.Edge ((pullback.snd w₀ p).app _ y₀) ((pullback.snd w₁ p).app _ y₁)),
        (pullback.fst w₀ p).app _ y₀ = (pullback.fst w₁ p).app _ y₁ →
        p.app _ e.edge = H.app _ (track ((pullback.fst w₀ p).app _ y₀)) →
        SSet.π₀.mk (φ₀.app _ y₀) = SSet.π₀.mk (φ₁.app _ y₁) := by
  let J : MorphismProperty SSet.{0} := SSet.modelCategoryQuillen.J
  let d := MorphismProperty.factorizationData J.rlp.llp J.rlp (fst MW (Δ[1] : SSet.{0}))
  have : Fibration d.p := (SSet.modelCategoryQuillen.fibration_iff _).2 d.hp
  have : SSet.KanComplex d.Z := isFibrant_of_fibration d.p
  have : HasLiftingProperty d.i (terminal.from ME) :=
    d.hi _ ((SSet.modelCategoryQuillen.fibration_iff _).1
      (inferInstanceAs (Fibration (terminal.from ME))))
  have sqH : CommSq H d.i (terminal.from ME) (terminal.from d.Z) := ⟨terminal.hom_ext _ _⟩
  let H' : d.Z ⟶ ME := sqH.lift
  have hH' : d.i ≫ H' = H := sqH.fac_left
  have := Canon.fibration_pullback_fst H' p
  have : SSet.KanComplex (pullback H' p) := isFibrant_of_fibration (pullback.fst H' p)
  have comparison : ∀ {w : MW ⟶ ME} (ι : MW ⟶ MW ⊗ Δ[1]) (_ : ι ≫ H = w),
      Canon.IsWeakEquivalence ι → ∃ φ : pullback w p ⟶ pullback H' p,
        Canon.IsWeakEquivalence φ ∧ φ ≫ pullback.fst H' p = pullback.fst w p ≫ ι ≫ d.i ∧
          φ ≫ pullback.snd H' p = pullback.snd w p := by
    rintro w ι rfl hι
    refine ⟨pullback.map _ _ _ _ (ι ≫ d.i) (𝟙 _) (𝟙 _)
      (by rw [Category.comp_id, Category.assoc, hH']) (by simp),
      CobordismLow.Slices.isWeakEquivalence_pullback_map_flip _ _ (hι.comp (.of_anodyne d.hi))
        (.of_isIso _) (.of_isIso _),
      pullback.lift_fst _ _ _, ?_⟩
    rw [pullback.lift_snd, Category.comp_id]
  obtain ⟨φ₀, hφ₀, hf₀, hs₀⟩ := comparison _ h₀ (Canon.isWeakEquivalence_ι MW).1
  obtain ⟨φ₁, hφ₁, hf₁, hs₁⟩ := comparison _ h₁ (Canon.isWeakEquivalence_ι MW).2
  refine ⟨pullback H' p, inferInstance, φ₀, φ₁, fun {V} s G hG ↦
    pullback.lift (s ▷ _ ≫ d.i) G (by rw [Category.assoc, hH', hG]), hφ₀, hφ₁,
    fun {V} s G hG e₀ e₁ ↦ ⟨?_, ?_⟩, fun y₀ y₁ e hy he ↦ ?_⟩
  · refine pullback.hom_ext ?_ ?_
    · simp only [Category.assoc, pullback.lift_fst, hf₀, pullback.lift_fst_assoc]
      exact SSet.ι₀_comp_assoc s _
    · simp only [Category.assoc, pullback.lift_snd, hs₀]
  · refine pullback.hom_ext ?_ ?_
    · simp only [Category.assoc, pullback.lift_fst, hf₁, pullback.lift_fst_assoc]
      exact SSet.ι₁_comp_assoc s _
    · simp only [Category.assoc, pullback.lift_snd, hs₁]
  · set a := (pullback.fst w₀ p).app _ y₀
    let q : (Δ[1] : SSet.{0}) ⟶ pullback H' p :=
      pullback.lift (SSet.yonedaEquiv.symm (d.i.app _ (track a)))
        (SSet.yonedaEquiv.symm e.edge) (SSet.yonedaEquiv.injective (by
          rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
            Equiv.apply_symm_apply, ← NatTrans.comp_app_apply, hH', he]))
    have hqf : (pullback.fst H' p).app _ (SSet.yonedaEquiv q) = d.i.app _ (track a) := by
      rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, Equiv.apply_symm_apply]
    have hqs : (pullback.snd H' p).app _ (SSet.yonedaEquiv q) = e.edge := by
      rw [← SSet.yonedaEquiv_comp, pullback.lift_snd, Equiv.apply_symm_apply]
    have ext₀ : ∀ (x y : (pullback H' p : SSet.{0}) _⦋0⦌),
        (pullback.fst H' p).app _ x = (pullback.fst H' p).app _ y →
        (pullback.snd H' p).app _ x = (pullback.snd H' p).app _ y → x = y :=
      fun x y hx hy ↦ SSet.yonedaEquiv.symm.injective (pullback.hom_ext
        (SSet.yonedaEquiv.injective (by
          rwa [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
            Equiv.apply_symm_apply]))
        (SSet.yonedaEquiv.injective (by
          rwa [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
            Equiv.apply_symm_apply])))
    refine SSet.π₀.sound (SSet.Edge.mk (SSet.yonedaEquiv q) ?_ ?_)
    · refine ext₀ _ _ ?_ ?_ <;> rw [SSet.δ_naturality_apply, ← NatTrans.comp_app_apply]
      · rw [hqf, hf₀, ← SSet.δ_naturality_apply, δ_one_track]
        simp only [NatTrans.comp_app_apply]
        rfl
      · rw [hqs, hs₀]
        exact e.src_eq
    · refine ext₀ _ _ ?_ ?_ <;> rw [SSet.δ_naturality_apply, ← NatTrans.comp_app_apply]
      · rw [hqf, hf₁, ← SSet.δ_naturality_apply, δ_zero_track]
        simp only [NatTrans.comp_app_apply, ← hy]
      · rw [hqs, hs₁]
        exact e.tgt_eq

variable [SSet.KanComplex MW] [SSet.KanComplex ME] [Fibration p]

/-- A point lies in the carried components exactly when the end of any one lift of the track of
its first part is chosen. -/
theorem mk_mem_homotopyClasses_iff (h₀ : SSet.ι₀ ≫ H = w₀) (h₁ : SSet.ι₁ ≫ H = w₁)
    (U : Set (SSet.π₀ (pullback w₁ p : SSet.{0})))
    {y₀ : (pullback w₀ p : SSet.{0}) _⦋0⦌} {y₁ : (pullback w₁ p : SSet.{0}) _⦋0⦌}
    (e : SSet.Edge ((pullback.snd w₀ p).app _ y₀) ((pullback.snd w₁ p).app _ y₁))
    (hy : (pullback.fst w₀ p).app _ y₀ = (pullback.fst w₁ p).app _ y₁)
    (he : p.app _ e.edge = H.app _ (track ((pullback.fst w₀ p).app _ y₀))) :
    SSet.π₀.mk y₀ ∈ homotopyClasses H p U ↔ SSet.π₀.mk y₁ ∈ U := by
  refine ⟨fun ⟨z₀, z₁, f, hz, hU, hzf, hf⟩ ↦ ?_, fun hU ↦ ⟨y₀, y₁, e, rfl, hU, hy, he⟩⟩
  obtain ⟨P, _, φ₀, φ₁, θ, hφ₀, hφ₁, -, key⟩ := exists_cylinderPairs (p := p) h₀ h₁
  suffices SSet.π₀.mk y₁ = SSet.π₀.mk z₁ by rwa [this]
  refine hφ₁.bijective_mapπ₀.1 ?_
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, ← key _ _ e hy he, ← key _ _ f hzf hf, ← SSet.mapπ₀_mk,
    ← SSet.mapπ₀_mk, hz]

/-- **Carried components.** A pair of a map to the first part and a homotopy of maps to the
second over the homotopy of the base is at the start an equivalence onto the carried components
when it is one onto the chosen components at the end. -/
theorem exists_isWeakEquivalence_homotopyClasses (h₀ : SSet.ι₀ ≫ H = w₀) (h₁ : SSet.ι₁ ≫ H = w₁)
    {s : MV ⟶ MW} (G : MV ⊗ Δ[1] ⟶ MR) (hG : G ≫ p = s ▷ _ ≫ H) {r₀ r₁ : MV ⟶ MR}
    (hG₀ : SSet.ι₀ ≫ G = r₀) (hG₁ : SSet.ι₁ ≫ G = r₁) (e₀ : s ≫ w₀ = r₀ ≫ p)
    (e₁ : s ≫ w₁ = r₁ ≫ p) (U : Set (SSet.π₀ (pullback w₁ p : SSet.{0})))
    (hU : ∃ h, Canon.IsWeakEquivalence (componentsLift U (pullback.lift s r₁ e₁) h)) :
    ∃ h, Canon.IsWeakEquivalence
      (componentsLift (homotopyClasses H p U) (pullback.lift s r₀ e₀) h) := by
  subst hG₀ hG₁
  obtain ⟨P, _, φ₀, φ₁, θ, hφ₀, hφ₁, hθ, key⟩ := exists_cylinderPairs (p := p) h₀ h₁
  obtain ⟨hθ₀, hθ₁⟩ := hθ s G hG e₀ e₁
  have := Canon.fibration_pullback_fst w₀ p
  have := Canon.fibration_pullback_fst w₁ p
  have : SSet.KanComplex (pullback w₀ p) := isFibrant_of_fibration (pullback.fst w₀ p)
  have : SSet.KanComplex (pullback w₁ p) := isFibrant_of_fibration (pullback.fst w₁ p)
  -- the chosen components at the end, in the cylinder
  obtain ⟨hmem, hwe⟩ := hU
  have himage : ∀ z, SSet.π₀.mk ((pullback.lift s _ e₁ ≫ φ₁).app (op ⦋0⦌) z) ∈
      SSet.mapπ₀ φ₁ '' U := fun z ↦ by
    rw [NatTrans.comp_app_apply, ← SSet.mapπ₀_mk]
    exact ⟨_, hmem z, rfl⟩
  have hend : Canon.IsWeakEquivalence
      (componentsLift (SSet.mapπ₀ φ₁ '' U) (pullback.lift s _ e₁ ≫ φ₁) himage) := by
    have hk : Canon.IsWeakEquivalence (componentsImage φ₁ U) :=
      Canon.isWeakEquivalence_componentsLift hφ₁ (S := U) (T := SSet.mapπ₀ φ₁ '' U)
        (fun c ↦ ⟨fun hc ↦ ⟨c, hc, rfl⟩, fun ⟨d, hd, hdc⟩ ↦ hφ₁.bijective_mapπ₀.1 hdc ▸ hd⟩)
        (Canon.componentsLift_ι _ _ _)
    have e : componentsLift (SSet.mapπ₀ φ₁ '' U) (pullback.lift s _ e₁ ≫ φ₁) himage =
        componentsLift U _ hmem ≫ componentsImage φ₁ U :=
      (cancel_mono (componentsSubcomplex P _).ι).1 (by
        rw [Category.assoc, Canon.componentsLift_ι, Canon.componentsLift_ι, ← Category.assoc,
          Canon.componentsLift_ι])
    rw [e]
    exact hwe.comp hk
  obtain ⟨hstart, hwe₀⟩ := exists_isWeakEquivalence_componentsLift_of_isHomotopic
    (Canon.IsHomotopic.of_homotopy (θ s G hG) hθ₀ hθ₁) ⟨himage, hend⟩
  have hset : homotopyClasses H p U = SSet.mapπ₀ φ₀ ⁻¹' (SSet.mapπ₀ φ₁ '' U) := by
    refine Set.ext fun c ↦ ⟨?_, fun ⟨d, hd, hdc⟩ ↦ ?_⟩
    · rintro ⟨y₀, y₁, e, rfl, hy₁, hy, he⟩
      exact ⟨_, hy₁, by rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, key _ _ e hy he]⟩
    · obtain ⟨y₀, rfl⟩ := SSet.π₀.mk_surjective c
      obtain ⟨y₁, e, hy, he⟩ := exists_lift_track h₀ h₁ y₀
      refine ⟨y₀, y₁, e, rfl, ?_, hy, he⟩
      rwa [hφ₁.bijective_mapπ₀.1 (show SSet.mapπ₀ φ₁ (SSet.π₀.mk y₁) = SSet.mapπ₀ φ₁ d by
        rw [hdc, SSet.mapπ₀_mk, SSet.mapπ₀_mk, key _ _ e hy he])]
  rw [hset]
  exact ⟨fun z ↦ (by rw [Set.mem_preimage, SSet.mapπ₀_mk]; exact hstart z),
    CobordismLow.Slices.isWeakEquivalence_componentsLift_preimage hφ₀ _ rfl hwe₀ _⟩

end CobordismGeneral.Values
