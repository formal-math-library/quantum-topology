import Canon.DerivedGeometry.SurfaceTFT.Proofs.FoldCones.EndsPairing
import Canon.DerivedGeometry.SurfaceTFT.Proofs.FoldCones.Rigidity
import Canon.Lemmas.InfinityCat.CatTransfer.OverEquivalence
import Canon.Lemmas.InfinityCat.RelativeTensor.Uniqueness

/-!
# A colimit cone and a model of the second cone

Of two cones on a bar construction in the operad of presentable infinity-categories, with an edge
between their apices, let the first be a colimit cone with stable apex and the second have a
model: a universal balanced functor.  The edge is then invertible: the first retraction is
balanced, so it factors through the model, and the resulting endomorphism of the first apex fixes
the retraction.

## Main results

* `FieldTheoryResults.SurfaceTFT.isBalancedCocontinuous_retraction`: the first retraction is balanced.
* `FieldTheoryResults.SurfaceTFT.isEquivalence_apexFunctor_of_isBarModel`: the functor of the edge is an
  equivalence.
-/

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet Limits
open InfinityCat InfinityCat.NerveCone InfinityCat.PrLTensor InfinityFoundations

noncomputable section

namespace FieldTheoryResults.SurfaceTFT

variable {P : nerve (Join (DeltaN.{u + 1} 1)ᵒᵖ (Fin 2)) ⟶ PrLTensor.{w, u}}
  {A M N T : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {r : M ⟶ A} {l : N ⟶ A}

/-- The retraction of the first cone, read on a bar construction classified by the diagram of the
second, is balanced and cocontinuous in each variable. -/
theorem isBalancedCocontinuous_retraction (hidx : ForgetsNoEnd (endCone 0 ≫ P))
    (hpt : ((endCone 0 ≫ P) ≫ proj).app _ (rightVertex _ 0 0) = NFin.pt.{u + 1} 1)
    {R₀ : catElements (coneDiagram (endCone 0 ≫ P)) ⟶ apexCategory (endCone 0 ≫ P)}
    (hR₀ : InvertsTransport _ R₀)
    (h₀ : AreNaturallyEquivalent (catElements.inclusion _ apexVertex.{u} ≫ R₀) (𝟙 _))
    {f : catElements (barDiagram (endCone 1 ≫ P)) ⟶ pullback r l}
    (hf : IsClassifyingEquivalence (barDiagram (endCone 1 ≫ P)) (barToBase p r l) f)
    {i j : Fin (endsFamily (endCone 1 ≫ P)).1}
    {a : ((endsFamily (endCone 1 ≫ P)).2 i).carrier ⟶ (tensoredUnderlying p r : SSet.{u})}
    {b : ((endsFamily (endCone 1 ≫ P)).2 j).carrier ⟶ (tensoredUnderlying p l : SSet.{u})}
    (hne : i ≠ j) (hall : ∀ x, x = i ∨ x = j) (ha : InfinityCat.IsEquivalence a)
    (hb : InfinityCat.IsEquivalence b)
    (hends : AreNaturallyEquivalent
      (elements.fibreInclusion CatObj.forget (barDiagram (endCone 1 ≫ P))
          (NDelta.pt fun _ => ⦋0⦌) ≫
        fibreMap f hf.2.1 _ ≫ barEnds p r l)
      (CartesianMonoidalCategory.lift
        (piSSetProj (X := (PresentableFamily.toCatFamily (endsFamily (endCone 1 ≫ P))).member)
          i ≫ a)
        (piSSetProj (X := (PresentableFamily.toCatFamily (endsFamily (endCone 1 ≫ P))).member)
          j ≫ b)))
    {g : pullback r l ⟶ catElements (barDiagram (endCone 1 ≫ P))}
    (hgc : ∀ e, IsCoCartesianEdge (barToBase p r l) e →
      IsCoCartesianEdge (catElements.proj (barDiagram (endCone 1 ≫ P))) (g.app _ e))
    (hfg : AreNaturallyEquivalent (𝟙 _) (f ≫ g)) :
    IsBalancedCocontinuous.{w} p r l (g ≫ barPull (endCone 0 ≫ P) ≫ R₀) := by
  have : InnerFibration (catElements.proj (barDiagram (endCone 1 ≫ P))) :=
    (isCoCartesianFibration_catElementsProj _).1
  have : Quasicategory (NDelta.{u} 1) := inferInstanceAs (Quasicategory (nerve _))
  have : InnerFibration (barToBase p r l) := hf.1.1
  have : Quasicategory (catElements (barDiagram (endCone 1 ≫ P))) :=
    quasicategory_of_innerFibration (catElements.proj (barDiagram (endCone 1 ≫ P)))
  refine ⟨fun e he => ?_, ?_⟩
  · refine (isInvertibleEdge_iff_edge _).2 (hR₀ _ ?_)
    exact (isTransportEdge_elementsPull CatObj.forget barInclusion.{u}
      (coneDiagram (endCone 0 ≫ P)) _).2 ((isCoCartesianEdge_iff_isTransportEdge _).1 (hgc e he))
  obtain ⟨o, ho, hoidx, hoedge⟩ := exists_productHom_barEdge hidx
  have hY : (vertexFamily ((endCone 0 ≫ P).app _ (rightVertex _ 0 0))).1 = 1 :=
    congrArg (fun z : ComposableArrows FinPtd.{u + 1} 0 => (z.obj 0).card) hpt
  have hφ := preservesColimitsSeparately_productHom hY o ho hoidx
  let φ : piSSet (fun k => ((endsFamily (endCone 1 ≫ P)).2 k).carrier) ⟶
      apexCategory (endCone 0 ≫ P) := CatFamily.productHom o
  obtain ⟨H, hH, hHφ⟩ := exists_endsPairing (φ := φ) hφ hne hall ha hb
  refine ⟨H, hH, ?_⟩
  let z := elements.fibreInclusion CatObj.forget (barDiagram (endCone 1 ≫ P))
    (NDelta.pt fun _ => ⦋0⦌)
  have hE : InfinityCat.IsEquivalence
      (z ≫ fibreMap f hf.2.1 (NDelta.pt fun _ => ⦋0⦌)) :=
    (isEquivalence_fibreInclusion _ _).comp (hf.2.isEquivalence_fibreMap _)
  refine AreNaturallyEquivalent.cancel_isEquivalence_left hE ?_
  have e₁ : (z ≫ fibreMap f hf.2.1 _) ≫
      (fibre (barToBase p r l) (NDelta.pt fun _ => ⦋0⦌)).ι ≫ g ≫ barPull (endCone 0 ≫ P) ≫ R₀ =
        catElements.inclusion (barDiagram (endCone 1 ≫ P)) (NDelta.pt fun _ => ⦋0⦌) ≫
          (f ≫ g) ≫ barPull (endCone 0 ≫ P) ≫ R₀ := by
    simp only [Category.assoc]
    exact congrArg (z ≫ ·) ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ g ≫ barPull (endCone 0 ≫ P) ≫ R₀) (Straightening.fibreMap_ι f hf.2.1 _)).trans
        (Category.assoc _ _ _)))
  have e₂ : catElements.inclusion (barDiagram (endCone 1 ≫ P)) (NDelta.pt fun _ => ⦋0⦌) ≫
      barPull (endCone 0 ≫ P) ≫ R₀ =
        catElements.inclusion (coneDiagram (endCone 0 ≫ P))
          (barInclusion.{u}.app _ (NDelta.pt fun _ => ⦋0⦌)) ≫ R₀ :=
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ R₀)
      (CatLimits.inclusion_elementsPull (coneDiagram (endCone 0 ≫ P)) barInclusion.{u} _))
  have h₁ := (hfg.symm.comp_right (barPull (endCone 0 ≫ P) ≫ R₀)).comp_left
    (catElements.inclusion (barDiagram (endCone 1 ≫ P)) (NDelta.pt fun _ => ⦋0⦌))
  rw [Category.id_comp] at h₁
  refine (congrArg (fun v => AreNaturallyEquivalent v _) e₁).mpr ?_
  refine h₁.trans ((congrArg (fun v => AreNaturallyEquivalent v _) e₂).mpr ?_)
  refine (hoedge hR₀ h₀).trans (hHφ.symm.trans ?_)
  refine ((hends.comp_right H).symm.trans ?_)
  simp only [Category.assoc]
  exact areNaturallyEquivalent_refl _

/-- The functor between apices over the identity of one point preserves small colimits. -/
theorem preservesSmallColimits_apexFunctor
    (hP : (P ≫ proj).app _ (SSet.yonedaEquiv (rightSimplex _ 1)) =
      NFin.{u + 1}.σ 0 (NFin.pt 1)) : SSet.PreservesSmallColimits.{w} (apexFunctor P) := by
  have key : ∀ {X Y : PresentableFamily.{w, u}}, X.1 = 1 → Y.1 = 1 →
      ∀ o : PresentableFamily.toCatFamily X ⟶ PresentableFamily.toCatFamily Y,
        PresentableFamily.IsMultilinear.{w} o → (∀ q, CatFamily.index o q ≠ none) →
          SSet.PreservesSmallColimits.{w} (CatFamily.productHom o) := by
    rintro ⟨n, D⟩ Y (rfl : n = 1) hY o ho hidx
    have h := preservesColimitsSeparately_productHom hY o ho hidx (0 : Fin 1)
      fun q hq => absurd (Subsingleton.elim q (0 : Fin 1)) hq
    refine (congrArg SSet.PreservesSmallColimits.{w} ?_).mp
      (PresentableObj.preservesSmallColimits_comp
        (ProductOperators.isEquivalence_piSSetProj_single D).preservesSmallColimits h)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ CatFamily.productHom o)
      (piSSet_hom_ext (g := 𝟙 _) fun k => ?_)).trans (Category.id_comp _))
    obtain rfl : k = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    exact (Category.assoc _ _ _).trans ((congrArg
      (piSSetProj (X := fun k => (D k).carrier) (0 : Fin 1) ≫ ·)
      (piSSetInsert_proj_self (X := fun k => (D k).carrier) (0 : Fin 1) _)).trans
        ((Category.comp_id _).trans (Category.id_comp _).symm))
  let t := P.app _ (SSet.yonedaEquiv (rightSimplex (DeltaN.{u + 1} 1)ᵒᵖ 1))
  obtain ⟨o, ho, hedge, hi⟩ := exists_operatorArrow_toCatInfty t
    (x := P.app _ (rightVertex _ 1 0)) (y := P.app _ (rightVertex _ 1 1))
    ((SSet.δ_naturality_apply P 1 _).symm.trans (congrArg (P.app _) (ComposableArrows.ext₀ rfl)))
    ((SSet.δ_naturality_apply P 0 _).symm.trans (congrArg (P.app _) (ComposableArrows.ext₀ rfl)))
  have hcard : ∀ {a b : ℕ} (α : FinPtd.of.{u + 1} a ⟶ FinPtd.of b),
      ComposableArrows.mk₁ α = NFin.{u + 1}.σ 0 (NFin.pt 1) →
        a = 1 ∧ b = 1 ∧ ∀ q, (α : Fin a → Option (Fin b)) q ≠ none := by
    intro a b α h
    obtain rfl : a = 1 := congrArg (fun z : ComposableArrows FinPtd.{u + 1} 1 => (z.obj 0).card) h
    obtain rfl : b = 1 := congrArg (fun z : ComposableArrows FinPtd.{u + 1} 1 => (z.obj 1).card) h
    obtain rfl : α = 𝟙 _ := Arrow.mk_injective _ _
      (ComposableArrows.arrowEquiv.symm.injective (a₁ := Arrow.mk α) (a₂ := Arrow.mk (𝟙 _))
        (h.trans (nerve.σ₀_mk₀_eq (FinPtd.of.{u + 1} 1))))
    exact ⟨rfl, rfl, fun q => Option.some_ne_none q⟩
  obtain ⟨hx, hy, hq⟩ := hcard _ (hi.symm.trans hP)
  refine (congrArg SSet.PreservesSmallColimits.{w} ?_).mp (key hx hy o ho hq)
  have h := (CatTransfer.arrowOfEdge_edge ((Edge.mk (X := SSet.uliftFunctor.{u + 1, u}.obj
    (nerve (Join (DeltaN.{u} 1)ᵒᵖ (Fin 2)))) (ULift.up apexShapeEdge.{u}.edge)
    (congrArg ULift.up apexShapeEdge.src_eq) (congrArg ULift.up apexShapeEdge.tgt_eq)).map
      (doubleDiagram P))).symm.trans
        ((congrArg (Straightening.arrowOfEdge (C := CatObj.{u})) ?_).trans hedge)
  · exact (Arrow.mk_injective _ _ h).symm
  · exact congrArg (toCatInfty.app _) (congrArg (P.app _) (ComposableArrows.ext₁ rfl rfl rfl))

/-- **The functor between the apices of a colimit cone with stable apex and of a cone with a
model is an equivalence.** -/
theorem isEquivalence_apexFunctor_of_isBarModel
    (h₀ : IsColimitOver proj (endCone 0 ≫ P))
    (hP : (P ≫ proj).app _ (SSet.yonedaEquiv (rightSimplex _ 1)) =
      NFin.{u + 1}.σ 0 (NFin.pt 1))
    (hidx : ForgetsNoEnd (endCone 0 ≫ P)) {Q : pullback r l ⟶ T}
    (hQ : IsBarModel (endCone 1 ≫ P) p r l Q)
    (hst : SSet.IsStableCategory (apexCategory (endCone 0 ≫ P))) :
    InfinityCat.IsEquivalence (apexFunctor P) := by
  have hpt : ∀ k : Fin 2, (P ≫ proj).app _ (rightVertex _ 1 k) = NFin.pt.{u + 1} 1 := fun k => by
    have h := congrArg (NFin.{u + 1}.δ k.rev) hP
    rw [← SSet.δ_naturality_apply] at h
    fin_cases k
    · refine Eq.trans ?_ (h.trans (SSet.δ_comp_σ_succ_apply (n := 0) 0 _))
      exact congrArg ((P ≫ proj).app _) (ComposableArrows.ext₀ rfl)
    · refine Eq.trans ?_ (h.trans (SSet.δ_comp_σ_self_apply (n := 0) 0 _))
      exact congrArg ((P ≫ proj).app _) (ComposableArrows.ext₀ rfl)
  have hpt₀ : ((endCone 0 ≫ P) ≫ proj).app _ (rightVertex _ 0 0) = NFin.pt.{u + 1} 1 :=
    Eq.trans (congrArg ((P ≫ proj).app _) (ComposableArrows.ext₀ rfl)) (hpt 0)
  obtain ⟨hQu, f, hf, ⟨R, hR, hRe, hRQ⟩, i, j, a, b, hne, hall, ha, hb, hends⟩ := hQ
  obtain ⟨⟨qT, hTp⟩, hTs, hQb, -⟩ := id hQu
  obtain ⟨R₀, hR₀, hi₀⟩ := exists_apexRetraction_coneDiagram (endCone 0 ≫ P)
  obtain ⟨R₁, hR₁, hi₁⟩ := exists_apexRetraction_coneDiagram (endCone 1 ≫ P)
  obtain ⟨-, -, g, -, hgc, hfg, hgf⟩ :=
    CatTransfer.exists_inverse_preserving (isCoCartesianFibration_catElementsProj _) hf.1 hf.2
  -- the model's retraction
  let e₁ := catElements.inclusion (coneDiagram (endCone 1 ≫ P)) apexVertex.{u} ≫ R
  have hRR₁ : AreNaturallyEquivalent R (R₁ ≫ e₁) := by
    refine InvertsTransport.areNaturallyEquivalent_of_isTerminal (isTerminalRightLast _ 0) hR
      (fun c hc => LocalizationExistence.isInvertibleEdge_app e₁ (hR₁ c hc)) ?_
    have h := hi₁.comp_right e₁
    rw [Category.id_comp, Category.assoc] at h
    exact h.symm
  let c : apexCategory (endCone 0 ≫ P) ⟶ T := apexFunctor P ≫ e₁
  -- the retraction of the first cone factors through the model
  have hX₀ : InfinityCat.IsPresentable.{w} (apexCategory (endCone 0 ≫ P)) := by
    have hY : (vertexFamily ((endCone 0 ≫ P).app _ (rightVertex _ 0 0))).1 = 1 :=
      congrArg (fun z : ComposableArrows FinPtd.{u + 1} 0 => (z.obj 0).card) hpt₀
    have key : ∀ X : PresentableFamily.{w, u}, X.1 = 1 →
        InfinityCat.IsPresentable.{w}
          (CatFamily.productObj (PresentableFamily.toCatFamily X)).carrier := by
      rintro ⟨n, D⟩ (rfl : n = 1)
      exact ProductOperators.isPresentable_product_single D
    exact key _ hY
  let G₀ := g ≫ barPull (endCone 0 ≫ P) ≫ R₀
  obtain ⟨d, hdc, hd⟩ := hQu.exists_factor hX₀ hst
    (isBalancedCocontinuous_retraction hidx hpt₀ hR₀ hi₀ hf hne hall ha hb hends hgc
      hfg.areNaturallyEquivalent)
  have hG₀ : AreNaturallyEquivalent (G₀ ≫ c) Q := by
    have h₁ := (areNaturallyEquivalent_barPull_comp hR₀ hi₀ hR₁ hi₁).comp_right e₁
    simp only [Category.assoc] at h₁
    have h₂ := (h₁.symm.trans ((hRR₁.symm.comp_left _).trans hRQ)).comp_left g
    have h₃ := hgf.areNaturallyEquivalent.comp_right Q
    rw [Category.id_comp, Category.assoc] at h₃
    simp only [Category.assoc, G₀, c]
    exact h₂.trans h₃
  have hcc : SSet.PreservesSmallColimits.{w} c :=
    PresentableObj.preservesSmallColimits_comp
      (preservesSmallColimits_apexFunctor hP) hRe.preservesSmallColimits
  have hdc' : AreNaturallyEquivalent (d ≫ c) (𝟙 T) := by
    refine hQu.areNaturallyEquivalent hTp hTs
      (PresentableObj.preservesSmallColimits_comp hdc hcc)
      (PresentableObj.preservesSmallColimits_id T) ?_
    rw [Category.comp_id, ← Category.assoc]
    exact (hd.comp_right c).trans hG₀
  have hψ : AreNaturallyEquivalent (barPull (endCone 0 ≫ P) ≫ R₀ ≫ c ≫ d)
      (barPull (endCone 0 ≫ P) ≫ R₀) := by
    have h₁ := ((hfg.areNaturallyEquivalent.comp_right
      (barPull (endCone 0 ≫ P) ≫ R₀ ≫ c ≫ d)))
    have h₂ := ((hG₀.comp_right d).trans hd).comp_left f
    have h₃ := hfg.areNaturallyEquivalent.comp_right (barPull (endCone 0 ≫ P) ≫ R₀)
    simp only [Category.id_comp, Category.assoc, G₀] at h₁ h₂ h₃
    exact h₁.trans (h₂.trans h₃.symm)
  have hψe : InfinityCat.IsEquivalence (c ≫ d) :=
    isEquivalence_of_fixes_retraction (endCone 0 ≫ P) h₀ hpt₀ hR₀ hi₀ (c ≫ d)
      (PresentableObj.preservesSmallColimits_comp hcc hdc) hψ
  have hce : InfinityCat.IsEquivalence c := by
    obtain ⟨q₀, -, k, hk₁, hk₂⟩ := id hψe
    refine ⟨q₀, qT, d, ?_, hdc'⟩
    -- `c ≫ d` is an idempotent equivalence
    have h₂ : AreNaturallyEquivalent ((c ≫ d) ≫ c ≫ d) (c ≫ d) := by
      have := (hdc'.comp_left c).comp_right d
      simpa only [Category.assoc, Category.comp_id] using this
    have h₃ := h₂.comp_left k
    have h₄ := hk₂.comp_right (c ≫ d)
    simp only [Category.id_comp, Category.assoc] at h₃ h₄
    exact (hk₂.symm.trans (h₃.symm.trans h₄))
  exact hRe.of_comp_right hce

end FieldTheoryResults.SurfaceTFT

end
