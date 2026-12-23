/-
Actions restricted to a part of the families of colours towards which every family splits.
-/
import Canon.Lemmas.ChainFactorization.ModuleInclusion
import Canon.Lemmas.InfinityCat.CoCartesianHomotopy
import Canon.Lemmas.InfinityCat.CylinderNerve
import Canon.Lemmas.InfinityCat.Stable.FullInclusion
import Canon.Lemmas.InfinityCat.StructuredArrowDescent
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.Transport

/-!
# Actions on an algebra restricted to a part

An action on `B` is determined by what it does on a part `L` of the families of colours of left
modules and a part `E₁` of `E`, if every object splits towards these parts.  So restriction is an
equivalence from the actions on `B` to the inert-preserving maps on these parts that are `B` at
the module colour (Lurie, *Higher algebra*, 2.2.4.9).

## Main definitions and results

* `FieldTheoryResults.DefectTriple.restrictedActions`: the inert-preserving maps on the parts.
* `FieldTheoryResults.DefectTriple.exists_restrictedActions_isEquivalence`: the equivalence.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite InfinityCat ChainFactorization

noncomputable section

namespace FieldTheoryResults.DefectTriple

/-- The homotopy of a natural transformation at an object is its edge. -/
theorem nerveHomotopy_app_σ {J D : Type u} [Category.{0} J] [Category.{0} D]
    {F F' : J ⥤ D} (α : F ⟶ F') (x : (nerve J) _⦋0⦌) :
    (nerveHomotopy α).app _ ((nerve J).σ 0 x, SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u}))) =
      ComposableArrows.mk₁ (α.app (nerveEquiv x)) := by
  obtain ⟨X, rfl⟩ := ComposableArrows.mk₀_surjective x
  refine Eq.trans (congrArg (fun z => (nerveHomotopy α).app (op ⦋1⦌) (z, _))
    (nerve.σ₀_mk₀_eq X)) ?_
  refine ComposableArrows.ext₁ rfl rfl ?_
  change (transformationFunctor α).map (X := ((0 : Fin 2), X)) (Y := ((1 : Fin 2), X))
    (homOfLE (show (0 : Fin 2) ≤ 1 by decide), _) = _
  simp [transformationFunctor]
  exact (by simp : α.app X = 𝟙 _ ≫ α.app X ≫ 𝟙 _)

/-- The component of the homotopy of a natural transformation is its edge. -/
theorem nerveHomotopy_component {J D : Type u} [Category.{0} J] [Category.{0} D]
    {F F' : J ⥤ D} (α : F ⟶ F') (x : (nerve J) _⦋0⦌) :
    SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ nerveHomotopy α) =
      ComposableArrows.mk₁ (α.app (nerveEquiv x)) :=
  (component_eq_app_σ _ _).trans (nerveHomotopy_app_σ α x)

/-- The homotopy of a natural transformation that a functor carries to another one. -/
theorem nerveHomotopy_comp_nerveMap {J D : Type u} [Category.{0} J] [Category.{0} D] {ι : J ⥤ D}
    {s : D ⥤ J} (ε : s ⋙ ι ⟶ 𝟭 D) (ε₁ : ι ⋙ s ⟶ 𝟭 J)
    (h : ∀ X, ι.map (ε₁.app X) = ε.app (ι.obj X)) :
    nerveHomotopy ε₁ ≫ nerveMap ι = nerveMap ι ▷ Δ[1] ≫ nerveHomotopy ε := by
  refine cylinder_hom_ext ?_ ?_ fun x => ?_
  · rw [ι₀_comp_assoc, ι₀_nerveHomotopy_assoc, ι₀_nerveHomotopy]
    rfl
  · rw [ι₁_comp_assoc, ι₁_nerveHomotopy_assoc, ι₁_nerveHomotopy]
    rfl
  · change _ = (nerveHomotopy ε).app _ ((nerveMap ι).app _ ((nerve J).σ 0 x),
      SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})))
    refine Eq.trans ?_ (congrArg (fun z => (nerveHomotopy ε).app (op ⦋1⦌) (z, _))
      (σ_naturality_apply (nerveMap ι) 0 x)).symm
    refine (congrArg ((nerveMap ι).app _) (nerveHomotopy_app_σ _ x)).trans ?_
    exact (nerveMap_app_mk₁ _ _).trans ((congrArg ComposableArrows.mk₁ (h _)).trans
      (nerveHomotopy_app_σ ε ((nerveMap ι).app _ x)).symm)

variable {E V : SSet.{u}} (p : E ⟶ NFin.{u}) (q : V ⟶ NFin.{u})

/-- The actions on an algebra are relative sections. -/
theorem algebraActions_eq (B : (FunTensor p q : SSet.{u}) _⦋0⦌) :
    algebraActions p q B = relativeSections q (smashProj moduleEnvelope p)
      (fun f => ∀ (e : (nerve ModuleFamily.{u}) _⦋1⦌) (e' : E _⦋1⦌),
        IsCoCartesianEdge moduleEnvelope e → IsCoCartesianEdge p e' →
          IsCoCartesianEdge q (f.app _ (e, e')))
      (moduleInclusion E) ((homVertexEquiv E V).symm B.1) := by
  show _ = _ ⊓ fibre _ _
  rw [Equiv.apply_symm_apply]
  rfl

section Part

variable {L E₁ : SSet.{u}} (ι : L ⟶ nerve ModuleFamily.{u}) (c : L _⦋0⦌) (j : E₁ ⟶ E)

variable (E₁) in
/-- The part `E₁` at an object of the part of families. -/
abbrev partColour : E₁ ⟶ L ⊗ E₁ :=
  lift (SSet.const c) (𝟙 _)

/-- The maps on a part of the families and `E₁` over the smash product that send pairs of edges
coCartesian among all families to coCartesian edges and are `B` at the colour `c`. -/
abbrev restrictedActions (B : E ⟶ V) : ((ihom (L ⊗ E₁)).obj V).Subcomplex :=
  relativeSections q ((ι ⊗ₘ j) ≫ smashProj moduleEnvelope p)
    (fun g => ∀ (e : L _⦋1⦌) (e' : E₁ _⦋1⦌),
      IsCoCartesianEdge moduleEnvelope (ι.app _ e) →
        IsCoCartesianEdge p (j.app _ e') → IsCoCartesianEdge q (g.app _ (e, e')))
    (partColour E₁ c) (j ≫ B)

/-- **Transport to a part.**  If every family splits towards the part `L` and every object of `E`
towards `E₁`, by coCartesian edges, restriction to the parts is an equivalence of the actions on
an algebra and the inert-preserving maps that are the algebra at the module colour. -/
theorem exists_restrictedActions_isEquivalence [Mono ι] [Mono j] (hq : IsCoCartesianFibration q)
    (B : (FunTensor p q : SSet.{u}) _⦋0⦌) (s : nerve ModuleFamily.{u} ⟶ L)
    (K : nerve ModuleFamily.{u} ⊗ Δ[1] ⟶ nerve ModuleFamily.{u}) (K₁ : L ⊗ Δ[1] ⟶ L)
    (hK₁ : K₁ ≫ ι = ι ▷ Δ[1] ≫ K) (hs : ι₀ ≫ K = s ≫ ι) (hK : ι₁ ≫ K = 𝟙 _)
    (hKc : ∀ x, IsCoCartesianEdge moduleEnvelope
      (yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ K)))
    (hsc : ∀ e, IsCoCartesianEdge moduleEnvelope e →
      IsCoCartesianEdge moduleEnvelope (ι.app _ (s.app _ e)))
    (hc : ι.app _ c = nerveEquiv.symm ModuleFamily.module.{u})
    (hcK : lift (SSet.const (nerveEquiv.symm ModuleFamily.module.{u})) (𝟙 Δ[1]) ≫ K =
      SSet.const (nerveEquiv.symm ModuleFamily.module.{u}))
    (σE : E ⟶ E₁) (H : E ⊗ Δ[1] ⟶ E)
    (H₁ : E₁ ⊗ Δ[1] ⟶ E₁) (hH₁ : H₁ ≫ j = j ▷ Δ[1] ≫ H)
    (hσ : ι₀ ≫ H = σE ≫ j) (hH : ι₁ ≫ H = 𝟙 E)
    (hHc : ∀ x : E _⦋0⦌, IsCoCartesianEdge p (yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ H)))
    (hσc : ∀ e : E _⦋1⦌, IsCoCartesianEdge p e → IsCoCartesianEdge p (j.app _ (σE.app _ e))) :
    ∃ i : (algebraActions p q B : SSet.{u}) ⟶
        (restrictedActions p q ι c j ((homVertexEquiv E V).symm B.1) : SSet.{u}),
      i ≫ (restrictedActions p q ι c j ((homVertexEquiv E V).symm B.1)).ι =
          (algebraActions p q B).ι ≫ (MonoidalClosed.pre (ι ⊗ₘ j)).app V ∧
        IsEquivalence i := by
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  rw [algebraActions_eq]
  let B' : E ⟶ V := (homVertexEquiv E V).symm B.1
  have hB : IsSymMonFunctor p q B' := (vertex_mem_fullSubcomplex_iff _).1 B.2.2
  let W := nerve ModuleFamily.{u} ⊗ E
  let W₁ := L ⊗ E₁
  let HW : W ⊗ Δ[1] ⟶ W := lift (fst _ E ▷ Δ[1] ≫ K) (snd _ E ▷ Δ[1] ≫ H)
  let HW₁ : W₁ ⊗ Δ[1] ⟶ W₁ :=
    lift (fst _ E₁ ▷ Δ[1] ≫ K₁) (snd _ _ ▷ Δ[1] ≫ H₁)
  let d : (nerve ModuleFamily.{u}) _⦋0⦌ := nerveEquiv.symm ModuleFamily.module.{u}
  have hcol : ∀ Z : SSet.{u}, (SSet.const c : Z ⟶ _) ≫ ι = SSet.const d :=
    fun Z => (SSet.const_comp _ _).trans (congrArg SSet.const hc)
  have hsd : s.app _ d = c := by
    refine (mono_iff_injective _).1 (inferInstance : Mono (ι.app (op ⦋0⦌))) ?_
    let z : (Δ[1] : SSet.{u}) _⦋0⦌ := ((ι₀ : nerve ModuleFamily.{u} ⟶ _ ⊗ Δ[1]).app _ d).2
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app hcK (op ⦋0⦌)) z
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app hs (op ⦋0⦌)) d).symm.trans
      (Eq.trans ?_ (h.trans ((const_app_zero d z).trans hc.symm)))
    exact congrArg (fun w => K.app (op ⦋0⦌) (w, z)) (const_app_zero d z).symm
  have hmi : partColour E₁ c ≫ (ι ⊗ₘ j) = j ≫ moduleInclusion E := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, tensorHom_fst, lift_fst_assoc, Category.assoc, moduleInclusion, lift_fst]
      exact (hcol _).trans (SSet.comp_const _ _).symm
    · rw [Category.assoc, tensorHom_snd, lift_snd_assoc, Category.id_comp, Category.assoc,
        moduleInclusion, lift_snd, Category.comp_id]
  have : Mono (moduleInclusion E) := SplitMono.mono ⟨snd _ E, lift_snd _ _⟩
  have : Mono (partColour E₁ c) := SplitMono.mono ⟨snd _ _, lift_snd _ _⟩
  have : Mono ((ι ⊗ₘ j)) := SSet.IsFullInclusion.mono_tensorHom _ _
  have hHm : H ≫ moduleInclusion E = moduleInclusion E ▷ Δ[1] ≫ HW := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · simp only [HW, moduleInclusion]
      rw [Category.assoc, lift_fst, Category.assoc, lift_fst, ← comp_whiskerRight_assoc, lift_fst]
      refine (SSet.comp_const _ _).trans ?_
      have e : (SSet.const d : E ⟶ _) ▷ Δ[1] =
          snd E Δ[1] ≫ lift (SSet.const d) (𝟙 Δ[1]) := by
        ext d t <;> rfl
      refine Eq.trans ?_ ((congrArg (· ≫ K) e).trans ((Category.assoc _ _ _).trans
        (congrArg (snd E Δ[1] ≫ ·) hcK))).symm
      exact (SSet.comp_const _ _).symm
    · simp only [HW, moduleInclusion]
      rw [Category.assoc, lift_snd, Category.assoc, lift_snd, ← comp_whiskerRight_assoc, lift_snd,
        id_whiskerRight, Category.id_comp, Category.comp_id]
  have hHW₁ : HW₁ ≫ (ι ⊗ₘ j) = (ι ⊗ₘ j) ▷ Δ[1] ≫ HW := by
    simp only [HW₁, HW]
    rw [lift_map, comp_lift, ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc,
      tensorHom_fst, tensorHom_snd, comp_whiskerRight_assoc, comp_whiskerRight_assoc,
      Category.assoc, Category.assoc, hK₁, hH₁]
  have hcomp : ∀ (x : (nerve ModuleFamily.{u}) _⦋0⦌) (a : E _⦋0⦌),
      lift (SSet.const ((x, a) : (W : SSet.{u}) _⦋0⦌)) (𝟙 Δ[1]) ≫ HW =
        lift (lift (SSet.const x) (𝟙 _) ≫ K) (lift (SSet.const a) (𝟙 _) ≫ H) := fun x a => by
    ext n t <;> rfl
  have hcomp₁ : ∀ (x : L _⦋0⦌) (a : E₁ _⦋0⦌),
      lift (SSet.const ((x, a) : (W₁ : SSet.{u}) _⦋0⦌)) (𝟙 Δ[1]) ≫ HW₁ =
        lift (lift (SSet.const x) (𝟙 _) ≫ K₁) (lift (SSet.const a) (𝟙 _) ≫ H₁) := fun x a => by
    ext n t <;> rfl
  refine exists_transport_isEquivalence hq (σ := s ⊗ₘ σE) (H := HW) (jA := j)
    (σA := σE) (HA := H) (H₁ := HW₁) (HA₁ := H₁) ?_ ?_ hmi ?_ hHm hHW₁ ?_ ?_ (fun a => ?_)
    _ (fun f _ hf e e' he he' => hf _ _ he he') (fun f _ hf w => ?_)
    (fun g _ hg w => ?_) (fun g Λ _ hg h₀ _ hΛ e e' he he' => ?_)
  · simp only [HW]
    rw [tensorHom_comp_tensorHom, comp_lift, ι₀_comp_assoc, ι₀_comp_assoc, hs, hσ]
    rfl
  · simp only [HW]
    rw [comp_lift, ι₁_comp_assoc, ι₁_comp_assoc, hK, hH, Category.comp_id, Category.comp_id]
    exact lift_fst_snd
  · refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, lift_fst, Category.assoc, tensorHom_fst, moduleInclusion, lift_fst_assoc]
      exact (SSet.comp_const _ _).trans ((SSet.const_comp _ _).trans
        (congrArg SSet.const hsd)).symm
    · rw [Category.assoc, lift_snd, Category.assoc, tensorHom_snd, moduleInclusion, lift_snd_assoc,
        Category.comp_id, Category.id_comp]
  · apply (cancel_mono ((ι ⊗ₘ j))).1
    rw [Category.assoc, Category.assoc, hmi, hHW₁, ← Category.assoc H₁, hH₁, Category.assoc, hHm,
      ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, hmi]
  · exact hB.1.trans (moduleInclusion_comp_smashProj p).symm
  · rw [← Category.assoc, SSet.yonedaEquiv_comp]
    exact hB.2 _ (hHc a)
  · obtain ⟨x, a⟩ := w
    refine (congrArg (IsCoCartesianEdge q) ((congrArg SSet.yonedaEquiv
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ f) (hcomp x a)))).trans
        (SSet.yonedaEquiv_comp _ f))).mpr ?_
    exact hf _ _ (hKc x) (hHc a)
  · obtain ⟨x, a⟩ := w
    refine (congrArg (IsCoCartesianEdge q) ((congrArg SSet.yonedaEquiv
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ g) (hcomp₁ x a)))).trans
        (SSet.yonedaEquiv_comp _ g))).mpr ?_
    refine hg _ _ ?_ ?_
    · refine (congrArg (IsCoCartesianEdge moduleEnvelope) ?_).mpr (hKc (ι.app _ x))
      refine (SSet.yonedaEquiv_comp (lift (SSet.const x) (𝟙 _) ≫ K₁) ι).symm.trans ?_
      rw [Category.assoc, hK₁, lift_whiskerRight_assoc, const_comp]
    · refine (congrArg (IsCoCartesianEdge p) ?_).mpr (hHc (j.app _ a))
      refine (SSet.yonedaEquiv_comp (lift (SSet.const a) (𝟙 _) ≫ H₁) j).symm.trans ?_
      rw [Category.assoc, hH₁, lift_whiskerRight_assoc, const_comp]
  · refine isCoCartesianEdge_app_end hq.1 Λ (e, e') ?_ hΛ
    rw [h₀]
    exact hg _ _ (hsc _ he) (hσc _ he')

end Part

end FieldTheoryResults.DefectTriple

end
