/-
Realizations of split simplicial modules over an algebra.
-/
import Canon.Bridge.Proofs.InfinityCat.PresentableAlgebras.ModuleColimitCones
import Canon.InfinityCat.Conservative
import Canon.InfinityCat.PreservedRealization
import Canon.Lemmas.InfinityCat.ForgetConservative
import Canon.Lemmas.InfinityCat.LeftModuleColimit
import Canon.Lemmas.InfinityCat.Monadicity.SplitAbsolute
import Canon.Lemmas.InfinityCat.Monadicity.SplitInvariance
import Canon.Lemmas.InfinityCat.RestrictionOfScalars.LastVertexEdges
import Canon.Lemmas.InfinityCat.Straightening.AssociatedUnique

/-!
# Realizations of split simplicial modules

Let `r : M ⟶ A` be left tensored over `p : A ⟶ N(Δᵒᵖ)` and `a` an algebra.  A simplicial module
over `a` whose underlying simplicial object is split has a colimit, which the forgetful map
preserves (Lurie, *Higher algebra*, Lemma 4.7.3.12 and Corollary 4.2.3.5): the cones used are
colimit cocones at the marked last entry that every map preserves, and the action keeps this.

## Main results

* `InfinityCat.IsLeftTensored.areNaturallyEquivalent_moduleValue`
* `InfinityCat.IsLeftTensored.hasPreservedRealization_leftModulesForget`
* `InfinityCat.IsLeftTensored.monadicity_conditions`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

variable {A M : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {r : M ⟶ A}

/-- The cone of a vertex becomes, at the marked last entry, a colimit cocone that every map
preserves. -/
def relativeCones.IsAbsoluteUnderlyingColimit {L : SSet.{u}} (p : A ⟶ NDelta.{u} 1)
    (z : (relativeCones r L) _⦋0⦌) : Prop :=
  ∀ (m : ℕ) (F : (fibre (r ≫ p) (NDelta.pt fun _ => ⦋m⦌) : SSet.{u}) ⟶ tensoredUnderlying p r),
    IsAssociatedFunctor (r ≫ p) (NDelta.lastVertexEdge m) F →
      ∀ (h : L ⊗ Δ[1] ⟶ (fibre (r ≫ p) (NDelta.pt fun _ => ⦋m⦌) : SSet.{u}))
        (x : (fibre (r ≫ p) (NDelta.pt fun _ => ⦋m⦌) : SSet.{u}) _⦋0⦌),
        h ≫ (fibre (r ≫ p) _).ι = relativeCones.coneAt z → x.1 = relativeCones.apexAt z →
          ∀ (Y : SSet.{u}) [Quasicategory Y] (Φ : (tensoredUnderlying p r : SSet.{u}) ⟶ Y),
            IsColimitCocone (h ≫ F ≫ Φ) ((F ≫ Φ).app _ x)

/-- The modules over an algebra are families of sections of `r ≫ p`. -/
theorem leftModulesOverIncl_uncurry_comp (a : (algebraObjects p) _⦋0⦌) :
    MonoidalClosed.uncurry (leftModulesOverIncl p r a) ≫ r ≫ p = fst _ _ := by
  let g : leftModulesOver p r a ⟶ (sections (r ≫ p) (𝟙 (NDelta.{u} 1)) : SSet.{u}) :=
    (fibre (leftModulesToAlgebras p r) a).ι ≫ Subcomplex.homOfLE inf_le_left
  exact (uncurry_sections_comp g).trans (Category.comp_id _)

open relativeCones

namespace IsLeftTensored

variable (hr : IsLeftTensored p r)

include hr

/-- An absolute colimit at the marked last entry is a colimit there. -/
theorem isUnderlyingColimit_of_isAbsolute {L : SSet.{u}} (z : (relativeCones r L) _⦋0⦌)
    (hz : IsAbsoluteUnderlyingColimit p z) : IsUnderlyingColimit p z := by
  intro m F hF h x hh hx
  have : InnerFibration (r ≫ p) := hr.isCoCartesianFibration.1
  have : Quasicategory (NDelta.{u} 1) := inferInstanceAs (Quasicategory (nerve _))
  simpa using hz m F hF h x hh hx _ (𝟙 _)

/-- Transports keep absolute colimits at the marked last entry. -/
theorem isAbsoluteUnderlyingColimit_of_isTransportEdge {L : SSet.{u}}
    (z z' : (relativeCones r L) _⦋0⦌) (e : Edge z z') (he : IsTransportEdge p e.edge)
    (hz : IsAbsoluteUnderlyingColimit p z) : IsAbsoluteUnderlyingColimit p z' := by
  intro m' F' hF' h' x' hh' hx' Y _ Φ
  obtain ⟨m, F, h, x, hF, hh, hx, T, -, a, hTa⟩ :=
    hr.exists_action_of_isTransportEdge z z' e he hF' hh' hx'
  have key := hz m F hF h x hh hx Y
    ((lift (SSet.const a) (𝟙 (tensoredUnderlying p r : SSet.{u})) ≫ T) ≫ Φ)
  exact hTa Y Φ (by simpa only [Category.assoc, NatTrans.comp_app, ConcreteCategory.comp_apply]
    using key)

/-- Over a diagram that is split at the marked last entry there is a cone that is an absolute
colimit there. -/
theorem exists_isAbsoluteUnderlyingColimit (w : (relativeDiagrams r (NDelta.{u} 1)) _⦋0⦌)
    (hw : ∀ (m : ℕ)
      (F : (fibre (r ≫ p) (NDelta.pt fun _ => ⦋m⦌) : SSet.{u}) ⟶ tensoredUnderlying p r),
      IsAssociatedFunctor (r ≫ p) (NDelta.lastVertexEdge m) F →
        ∀ d' : NDelta.{u} 1 ⟶ (fibre (r ≫ p) (NDelta.pt fun _ => ⦋m⦌) : SSet.{u}),
          d' ≫ (fibre (r ≫ p) _).ι =
            lift (𝟙 (NDelta.{u} 1)) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫
              relativeDiagrams.diagram (SSet.yonedaEquiv.symm w) →
          IsSplitSimplicialObject (d' ≫ F)) :
    ∃ z, (toDiagrams r _).app _ z = w ∧ IsAbsoluteUnderlyingColimit p z := by
  have : InnerFibration (r ≫ p) := hr.isCoCartesianFibration.1
  have : Quasicategory (NDelta.{u} 1) := inferInstanceAs (Quasicategory (nerve _))
  obtain ⟨z, hzw, hz⟩ := hr.exists_isUnderlyingColimit_of_exists w fun m F hF d' hd' => by
    obtain ⟨W, hW⟩ := hw m F hF d' hd'
    obtain ⟨h, h₀, hh, -⟩ := exists_isColimitCocone_of_split (d' ≫ F) W hW
    exact ⟨h, _, h₀, hh⟩
  refine ⟨z, hzw, fun m F hF h x hh hx Y _ Φ => ?_⟩
  have hd : (ι₀ ≫ h) ≫ (fibre (r ≫ p) _).ι =
      lift (𝟙 (NDelta.{u} 1)) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫
        relativeDiagrams.diagram (SSet.yonedaEquiv.symm w) := by
    rw [Category.assoc, hh, ← hzw,
      show SSet.yonedaEquiv.symm ((toDiagrams r (NDelta.{u} 1)).app _ z) =
        SSet.yonedaEquiv.symm z ≫ toDiagrams r (NDelta.{u} 1) from
          (SSet.yonedaEquiv_symm_comp _ _).symm, diagram_comp_toDiagrams,
      ← ι₀_comp_assoc, ← coneAt_app]
    refine congrArg (fun y => ι₀ ≫ coneAt y) ?_
    refine (SSet.yonedaEquiv.apply_symm_apply z).symm.trans
      (congrArg ((SSet.yonedaEquiv.symm z).app (op ⦋0⦌)) ?_)
    exact SSet.stdSimplex.ext _ _ fun _ => Subsingleton.elim (α := Fin 1) _ _
  simpa only [Category.assoc, NatTrans.comp_app, ConcreteCategory.comp_apply] using
    (hz m F hF h x hh hx).comp_of_isSplit
      ((congrArg IsSplitSimplicialObject (Category.assoc (ι₀ (X := NDelta.{u} 1)) h F)).mp
        (hw m F hF _ hd)) Φ

variable (a : (algebraObjects p) _⦋0⦌)

/-- **The values of the modules over an algebra at an interval**, moved to the marked last entry,
are the underlying objects, up to natural equivalence. -/
theorem areNaturallyEquivalent_moduleValue (n : ℕ)
    {F : (fibre (r ≫ p) (NDelta.pt fun _ => ⦋n⦌) : SSet.{u}) ⟶ tensoredUnderlying p r}
    (hF : IsAssociatedFunctor (r ≫ p) (NDelta.lastVertexEdge n) F)
    (E : leftModulesOver p r a ⟶ (fibre (r ≫ p) (NDelta.pt fun _ => ⦋n⦌) : SSet.{u}))
    (hE : E ≫ (fibre (r ≫ p) _).ι =
      leftModulesOverIncl p r a ≫ evalVertex M (NDelta.pt fun _ => ⦋n⦌)) :
    AreNaturallyEquivalent (E ≫ F) (leftModulesForget p r a) := by
  let X : SSet.{u} := leftModulesOver p r a
  let U : NDelta.{u} 1 ⊗ X ⟶ M := MonoidalClosed.uncurry (leftModulesOverIncl p r a)
  let e := NDelta.lastVertexEdge.{u} n
  let G : X ⊗ Δ[1] ⟶ M := lift (snd _ _ ≫ SSet.yonedaEquiv.symm e.edge) (fst _ _) ≫ U
  have hU : U ≫ r ≫ p = fst _ _ := leftModulesOverIncl_uncurry_comp a
  obtain ⟨θ, hθ, hθ₀, hθ₁⟩ := id hF
  have hend : ∀ k : (NDelta.{u} 1) _⦋0⦌,
      lift (SSet.const k) (𝟙 X) ≫ U = leftModulesOverIncl p r a ≫ evalVertex M k := fun k => by
    simp only [U, evalVertex, MonoidalClosed.uncurry_eq, comp_lift_assoc, comp_const,
      Category.comp_id, lift_whiskerLeft_assoc, Category.id_comp]
  have hG₀ : ι₀ ≫ G = leftModulesOverIncl p r a ≫ evalVertex M (NDelta.pt fun _ => ⦋n⦌) := by
    rw [← hend, comp_lift_assoc, ι₀_fst, ι₀_snd_assoc, const_comp, yonedaEquiv_symm_app_zero,
      e.src_eq]
  have hG₁ : ι₁ ≫ G = leftModulesForget p r a ≫ (tensoredUnderlying p r).ι := by
    rw [comp_lift_assoc, ι₁_fst, ι₁_snd_assoc, const_comp, yonedaEquiv_symm_app_one, e.tgt_eq,
      hend]
    rfl
  have : InnerFibration (r ≫ p) := hr.isCoCartesianFibration.1
  have : Quasicategory (NDelta.{u} 1) := inferInstanceAs (Quasicategory (nerve _))
  have : Quasicategory (tensoredUnderlying p r : SSet.{u}) := inferInstance
  refine (AreNaturallyEquivalent.symm_of_quasicategory ?_)
  refine hr.isCoCartesianFibration.areNaturallyEquivalent_of_transformations e.tgt_eq
    (G := G) (G' := E ▷ Δ[1] ≫ θ) ⟨?_, fun v => ?_⟩ ⟨?_, fun v => ?_⟩ ?_ hG₁ ?_
  · exact (Category.assoc _ U (r ≫ p)).trans
      ((congrArg (lift _ _ ≫ ·) hU).trans (lift_fst _ _))
  · refine (congrArg (IsCoCartesianEdge (r ≫ p)) ?_).mpr
      (((vertex_mem_fullSubcomplex_iff _).1 v.1.2.2).isCoCartesianEdge e.edge
        (isLastVertexEdge_lastVertexEdge n))
    rw [comp_lift_assoc, lift_fst, lift_snd_assoc, Category.id_comp, SSet.yonedaEquiv_comp]
    refine Eq.trans ?_ (congrArg (fun φ : NDelta.{u} 1 ⟶ M => φ.app _ e.edge)
      (homVertexEquiv_symm_app_eq_lift_comp_uncurry (leftModulesOverIncl p r a) v)).symm
    exact congrArg (U.app _) (Prod.ext (SSet.yonedaEquiv.apply_symm_apply e.edge) rfl)
  · exact (Category.assoc _ θ (r ≫ p)).trans
      ((congrArg (E ▷ Δ[1] ≫ ·) hθ.1).trans (whiskerRight_snd_assoc _ _ _))
  · rw [← Category.assoc, lift_whiskerRight, const_comp]
    exact hθ.2 _
  · rw [hG₀, ι₀_comp_assoc, hθ₀, hE]
  · rw [ι₁_comp_assoc, hθ₁]
    exact (Category.assoc _ _ _).symm

/-- **Split simplicial modules have realizations**, which the forgetful map preserves. -/
theorem hasPreservedRealization_leftModulesForget
    (W : SimplicialObjectIn (leftModulesOver p r a))
    (hW : IsGSplit (leftModulesForget p r a) W) :
    HasPreservedRealization (leftModulesForget p r a) W := by
  have : InnerFibration (r ≫ p) := hr.isCoCartesianFibration.1
  have : Quasicategory (NDelta.{u} 1) := inferInstanceAs (Quasicategory (nerve _))
  refine hr.exists_isColimitCocone_leftModulesOver hr.isUnderlyingColimit_of_isAbsolute
    hr.isAbsoluteUnderlyingColimit_of_isTransportEdge W fun dg hdg k =>
      hr.exists_isAbsoluteUnderlyingColimit _ fun m F hF d' hd' => ?_
  have hd : d' ≫ (fibre (r ≫ p) _).ι =
      W ≫ leftModulesOverIncl p r a ≫ evalVertex M k := by
    rw [hd', show SSet.yonedaEquiv.symm (dg.app _ k) = (SSet.const k : Δ[0] ⟶ _) ≫ dg from
      SSet.yonedaEquiv.injective (by
        rw [Equiv.apply_symm_apply, const_comp, SSet.yonedaEquiv_const]),
      relativeDiagrams.diagram_natural, hdg]
    simp only [evalVertex, MonoidalClosed.uncurry_eq, comp_lift_assoc, comp_const,
      Category.comp_id, lift_whiskerLeft_assoc]
    ext d t
    rfl
  obtain rfl : k = NDelta.pt fun _ => ⦋m⦌ := by
    let z₀ : (NDelta.{u} 1) _⦋0⦌ := NDelta.pt fun _ => ⦋0⦌
    refine Eq.trans ?_ ((vertex_mem_fibre_iff _ _ _).1 (d'.app _ z₀).2)
    rw [show (d'.app _ z₀).1 = _ from congrArg (fun φ : NDelta.{u} 1 ⟶ M => φ.app _ z₀) hd]
    have e : lift (SSet.const k) (𝟙 _) ≫
        MonoidalClosed.uncurry (leftModulesOverIncl p r a) =
          leftModulesOverIncl p r a ≫ evalVertex M k := by
      simp only [evalVertex, MonoidalClosed.uncurry_eq, comp_lift_assoc, comp_const,
        Category.comp_id, lift_whiskerLeft_assoc, Category.id_comp]
    refine Eq.trans ?_ (congrArg (fun φ : leftModulesOver p r a ⟶ NDelta.{u} 1 =>
      φ.app _ (W.app _ z₀)) (show (lift (SSet.const k) (𝟙 _) ≫
        MonoidalClosed.uncurry (leftModulesOverIncl p r a)) ≫ r ≫ p =
          (leftModulesOverIncl p r a ≫ evalVertex M k) ≫ r ≫ p by rw [e]))
    rw [Category.assoc, leftModulesOverIncl_uncurry_comp, lift_fst, const_app_vertex]
  have hEr : Subcomplex.range (leftModulesOverIncl p r a ≫
      evalVertex M (NDelta.pt fun _ => ⦋m⦌)) ≤
      fibre (r ≫ p) (NDelta.pt fun _ => ⦋m⦌) := by
    rintro d _ ⟨y, rfl⟩
    exact range_evalVertex_le (r ≫ p) (𝟙 _) _ inf_le_left d ⟨y.1, rfl⟩
  let E : leftModulesOver p r a ⟶ (fibre (r ≫ p) (NDelta.pt fun _ => ⦋m⦌) : SSet.{u}) :=
    Subcomplex.lift _ hEr
  have hdE : d' = W ≫ E := by
    rw [← cancel_mono (fibre (r ≫ p) _).ι, hd]
    exact ((Category.assoc W E _).trans (congrArg (W ≫ ·) (Subcomplex.lift_ι _ hEr))).symm
  refine hdE ▸ (hW : IsSplitSimplicialObject _).of_areNaturallyEquivalent ?_
  simpa only [Category.assoc] using
    (hr.areNaturallyEquivalent_moduleValue a m hF E (Subcomplex.lift_ι _ _)).comp_left W

/-- **Forgetting the action**, followed by an equivalence, is conservative, and every simplicial
module that it splits has a colimit that it preserves. -/
theorem monadicity_conditions {C : SSet.{u}}
    {U : (tensoredUnderlying p r : SSet.{u}) ⟶ C} (hU : IsEquivalence U) :
    IsConservative (leftModulesForget p r a ≫ U) ∧
      ∀ W : SimplicialObjectIn (leftModulesOver p r a),
        IsGSplit (leftModulesForget p r a ≫ U) W →
          HasPreservedRealization (leftModulesForget p r a ≫ U) W := by
  refine ⟨fun x y e he => isConservative_leftModulesForget hr a e
    (hU.isInvertibleEdge_of_map (e.map (leftModulesForget p r a))
      (isInvertibleEdge_of_edge_eq (f := e.map _) rfl he)), fun W hW => ?_⟩
  have := hU.1
  obtain ⟨-, -, g, hg, -⟩ := id hU
  obtain ⟨E, hE⟩ := hW
  have hsplit : IsGSplit (leftModulesForget p r a) W := by
    have hV : IsSplitSimplicialObject (W ≫ leftModulesForget p r a ≫ U ≫ g) :=
      ⟨E ≫ g, (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ g) hE).trans
        ((Category.assoc _ _ _).trans (congrArg (W ≫ ·) (Category.assoc _ _ _))))⟩
    refine hV.of_areNaturallyEquivalent ?_
    simpa only [Category.assoc, Category.comp_id] using
      hg.comp_left (W ≫ leftModulesForget p r a)
  obtain ⟨h, x, h₀, hh, hF⟩ := hr.hasPreservedRealization_leftModulesForget a W hsplit
  refine ⟨h, x, h₀, hh, ?_⟩
  exact (hU.isColimitCocone_comp_iff hF.1).2 hF

end IsLeftTensored

end InfinityCat
