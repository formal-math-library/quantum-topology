import Canon.Bridge.Proofs.InfinityCat.PresentableAlgebras.StepOneCones
import Canon.Bridge.Proofs.InfinityCat.SectionKan.StepOne
import Canon.Bridge.Proofs.InfinityCat.SectionKan.UnitAtVertex
import Canon.Lemmas.InfinityCat.AlgebraConservative
import Canon.Lemmas.InfinityCat.SectionKan.AlgebraSections
import Canon.Lemmas.InfinityCat.SectionKan.Detection
import Canon.Lemmas.InfinityCat.SectionKan.StageComponents

/-!
# A colimit cone at the corolla gives a universal arrow to restriction

In a presentably symmetric monoidal infinity-category let a section over the stage of semi-inert
maps be an algebra at time `1` and send inert maps to coCartesian edges at time `0`.  If its cone
at `{*, 1}` at time `1` is a colimit cone, it agrees with the left Kan extension there, so the
algebra receives a universal arrow from the diagram at time `0`, whose value at `{*, 1}` is that
of the section at the map to time `1` (Lurie, *Higher algebra*, Proposition 3.1.3.13).

## Main results

* `InfinityCat.SectionKan.exists_isUniversalArrow_restrictSub`
-/

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp

noncomputable section

namespace InfinityCat.SectionKan

open KanExtension

/-- A morphism of algebras that is invertible at `{*, 1}` is invertible, for sections. -/
theorem isInvertibleEdge_of_eq_operadAlgebras {C : SSet.{u}} {q : C ⟶ NFin.{u}}
    [IsSymmetricMonoidal q] {Z : ((ihom NFin.{u}).obj C).Subcomplex}
    (hZ : Z = operadAlgebras (𝟙 NFin.{u}) q) {s t : (Z : SSet.{u}) _⦋0⦌} (ε : Edge s t)
    (h : C.IsInvertibleEdge ((SSet.evalAt C (NFin.pt 1)).app _ ε.edge.1)) :
    IsInvertibleEdge ε := by
  subst hZ
  exact isInvertibleEdge_operadAlgebras ε h

/-- Universal arrows to a functor are universal for an equal functor. -/
theorem isUniversalArrow_of_hom_eq {C D : SSet.{u}} {F G : D ⟶ C} (h : F = G) {c : C _⦋0⦌}
    {d : D _⦋0⦌} {e : Edge c (F.app _ d)} (he : IsUniversalArrow F e) :
    IsUniversalArrow G (e.ofEq rfl (congrArg (fun φ ↦ φ.app _ d) h)) := by
  subst h
  exact he

variable {C : SymmetricMonoidalInfinityCategory.{u}}

/-- The object `{*, 1}` at time `0`. -/
abbrev bottomOne : Stage (fun _ : FinPtd.{u} ↦ True) FinPtd.semiInert :=
  (Stage.bottom _ _).obj (toSub FinPtd.semiInert (FinPtd.of 1))

/-- **A colimit cone at the corolla gives a universal arrow to restriction.** -/
theorem exists_isUniversalArrow_restrictSub (hC : C.IsPresentablySymmetricMonoidal.{w})
    (t : nerve (Stage (fun _ : FinPtd.{u} ↦ True) FinPtd.semiInert) ⟶ C.total)
    (htp : t ≫ (C.proj : C.total ⟶ nerve FinPtd.{u}) = nerveMap (Stage.proj _ _))
    (ht₀ : homVertexEquiv _ C.total (nerveMap (Stage.bottom _ _) ≫ t) ∈
      cartesianCondition (C.proj : C.total ⟶ nerve FinPtd.{u})
        (nerveMap (subIncl FinPtd.semiInert)) FinPtd.inertMaps)
    (ht₁ : homVertexEquiv _ C.total (nerveMap (Stage.top _ _) ≫ t) ∈
      cartesianCondition (C.proj : C.total ⟶ nerve FinPtd.{u})
        (𝟙 (nerve FinPtd.{u})) FinPtd.inertMaps)
    (hcol : NerveCone.IsColimitOver (C.proj : C.total ⟶ nerve FinPtd.{u})
      (nerveMap (KanExtension.cone (Stage.IsBottom (fun _ : FinPtd.{u} ↦ True) FinPtd.semiInert)
        (ComposableArrows.mk₀ ((Stage.top (fun _ : FinPtd.{u} ↦ True) FinPtd.semiInert).obj
          (FinPtd.of 1)))) ≫ t)) :
    ∃ (d : (fullSections (C.proj : C.total ⟶ nerve FinPtd.{u}) (𝟙 (nerve FinPtd.{u}))
          (cartesianCondition (C.proj : C.total ⟶ nerve FinPtd.{u}) (𝟙 (nerve FinPtd.{u}))
            FinPtd.inertMaps) : SSet.{u}) _⦋0⦌)
      (c : (fullSections (C.proj : C.total ⟶ nerve FinPtd.{u})
          (nerveMap (subIncl FinPtd.semiInert))
          (cartesianCondition (C.proj : C.total ⟶ nerve FinPtd.{u})
            (nerveMap (subIncl FinPtd.semiInert)) FinPtd.inertMaps) : SSet.{u}) _⦋0⦌)
      (e : Edge c ((restrictSub FinPtd.semiInert (C.proj : C.total ⟶ nerve FinPtd.{u})
          FinPtd.inertMaps).app _ d)),
      d.1 = homVertexEquiv _ C.total (nerveMap (Stage.top _ _) ≫ t) ∧
        c.1 = homVertexEquiv _ C.total (nerveMap (Stage.bottom _ _) ≫ t) ∧
        (evalVertex C.total (nerveEquiv.symm (toSub FinPtd.semiInert.{u} (FinPtd.of 1)))).app _
            e.edge.1 =
          t.app (op ⦋1⦌) (ComposableArrows.mk₁ ((Stage.toTop _ _).app bottomOne)) ∧
        IsUniversalArrow (restrictSub FinPtd.semiInert (C.proj : C.total ⟶ nerve FinPtd.{u})
          FinPtd.inertMaps) e := by
  let p : C.total ⟶ nerve FinPtd.{u} := C.proj
  let P₀ := cartesianCondition p (nerveMap (subIncl FinPtd.semiInert)) FinPtd.inertMaps
  let P₁ := cartesianCondition p (𝟙 (nerve FinPtd.{u})) FinPtd.inertMaps
  have hs : IsSymmetricMonoidal (C := C.total) C.proj := C.isSymmetricMonoidal
  have hp : IsCoCartesianFibration p := hs.isCoCartesianFibration
  have := hp.1
  have : Quasicategory C.total := quasicategory_of_innerFibration p
  have hA := quasicategory_fullSections p (nerveMap (subIncl FinPtd.semiInert)) P₀
  have hB := quasicategory_fullSections p (𝟙 (nerve FinPtd.{u})) P₁
  let O : FinPtd.{u} → Prop := fun _ ↦ True
  have := quasicategory_fullSections p
    (nerveMap (Stage.proj O FinPtd.semiInert) ≫ 𝟙 (nerve FinPtd.{u})) (stageCondition P₀ P₁)
  have hpre : ∀ s : ((ihom (nerve FinPtd.{u})).obj C.total) _⦋0⦌,
      ((MonoidalClosed.pre (nerveMap (Stage.top O FinPtd.semiInert))).app C.total).app _
        (((MonoidalClosed.pre (nerveMap (Stage.proj O FinPtd.semiInert))).app C.total).app _ s) =
          s := fun s ↦
    (homVertexEquiv (nerve FinPtd.{u}) C.total).symm.injective (by
      rw [homVertexEquiv_symm_pre_app, homVertexEquiv_symm_pre_app, ← Category.assoc,
        show nerveMap (Stage.top O FinPtd.semiInert) ≫ nerveMap (Stage.proj O FinPtd.semiInert) =
          𝟙 (nerve FinPtd.{u}) from rfl, Category.id_comp])
  obtain ⟨j, r, T, hjι, hrι, hr, hT₀, hT₁, hTj, hrT, hT⟩ := exists_stageReflection
    (O := O) (W := FinPtd.semiInert.{u}) p (𝟙 (nerve FinPtd.{u})) P₁ (stageCondition P₀ P₁)
    (fun _ h _ ↦ h.2)
    (fun s hs' _ ↦ ⟨pre_mem_cartesianCondition _ (Category.comp_id _) hs',
      show _ ∈ P₁ from (hpre s).symm ▸ hs'⟩)
  let St := fullSections p (nerveMap (Stage.proj O FinPtd.semiInert) ≫ 𝟙 (nerve FinPtd.{u}))
    (stageCondition P₀ P₁)
  let ρ : (St : SSet.{u}) ⟶ (fullSections p (nerveMap (subIncl FinPtd.semiInert)) P₀ : SSet.{u}) :=
    restrict (nerveMap (Stage.bottom O FinPtd.semiInert)) rfl fun _ h _ ↦ h.1
  have hρι : ρ ≫ (fullSections p _ P₀).ι = St.ι ≫
      (MonoidalClosed.pre (nerveMap (Stage.bottom O FinPtd.semiInert))).app C.total :=
    restrict_ι _ _ _
  have hrρ : r ≫ ρ = restrictSub FinPtd.semiInert p FinPtd.inertMaps := by
    refine (cancel_mono (fullSections p _ P₀).ι).1 ((Category.assoc _ _ _).trans ?_)
    rw [hρι, restrict_ι, reassoc_of% hrι]
    exact congrArg (_ ≫ ·) (congrArg (fun φ ↦ φ.app C.total)
      (MonoidalClosed.pre_map (nerveMap (Stage.bottom O FinPtd.semiInert))
        (nerveMap (Stage.proj O FinPtd.semiInert)))).symm
  have hext := exists_leftKanExtension_restrictBottom (p := p) (G := 𝟭 FinPtd.{u}) (O := O)
    (W := FinPtd.semiInert.{u}) (P₀ := P₀) (P₁ := P₁)
    (fun s hsp hs' b hb ↦ exists_cone_symmetric hC s hsp hs' b hb)
    (fun t' htp' ht₀' htc ↦ finPtd_mem_cartesianCondition hs _ ((congrArg (nerveMap (Stage.top O FinPtd.semiInert) ≫ ·) htp').trans rfl)
      (isCoCartesianEdge_symmetric t' htp' ht₀' htc))
  choose g hg hgi hgc using hext
  -- the vertex of the section
  obtain ⟨gt, hgt⟩ := exists_hom_sections (T := Δ[0]) (π := p)
    (u := nerveMap (Stage.proj O FinPtd.semiInert) ≫ 𝟙 (nerve FinPtd.{u})) (fst _ _ ≫ t)
    ((congrArg (fst (nerve (Stage O FinPtd.semiInert)) Δ[0] ≫ ·) htp).trans rfl)
  let z := gt.app _ (stdSimplex.obj₀Equiv.symm 0)
  have hz : (homVertexEquiv _ C.total).symm z.1 = t := by
    refine (homVertexEquiv_symm_app_eq_lift_comp_uncurry (gt ≫ (sections p _).ι) _).trans ?_
    rw [hgt, lift_fst_assoc, Category.id_comp]
  have hz₀ : ((MonoidalClosed.pre (nerveMap (Stage.bottom O FinPtd.semiInert))).app C.total).app _
      z.1 = homVertexEquiv _ C.total (nerveMap (Stage.bottom O FinPtd.semiInert) ≫ t) :=
    (homVertexEquiv _ C.total).symm.injective (by
      rw [homVertexEquiv_symm_pre_app, hz, Equiv.symm_apply_apply])
  have hz₁ : ((MonoidalClosed.pre (nerveMap (Stage.top O FinPtd.semiInert))).app C.total).app _
      z.1 = homVertexEquiv _ C.total (nerveMap (Stage.top O FinPtd.semiInert) ≫ t) :=
    (homVertexEquiv _ C.total).symm.injective (by
      rw [homVertexEquiv_symm_pre_app, hz, Equiv.symm_apply_apply])
  let m : (St : SSet.{u}) _⦋0⦌ := ⟨z.1, z.2, (vertex_mem_fullSubcomplex_iff _).2
    ⟨show _ ∈ P₀ from hz₀.symm ▸ ht₀, show _ ∈ P₁ from hz₁.symm ▸ ht₁⟩⟩
  have H₀ : ι₀ ≫ T ≫ ρ = ρ := by rw [reassoc_of% hT₀]
  have H₁ : ι₁ ≫ T ≫ ρ = j ≫ r ≫ ρ := by rw [reassoc_of% hT₁]
  have huniv := isUniversalArrow_componentEdge (A := ⟨_, hA⟩) (B := ⟨_, hB⟩) ρ j r T g hg hgi hr
    hT₀ hT₁ hTj hrT H₀ H₁ m fun ε hε ↦ ?_
  · refine ⟨j.app _ m, ρ.app _ m, (componentEdge (T ≫ ρ) H₀ H₁ m).ofEq rfl
      (congrArg (fun φ ↦ φ.app _ (j.app _ m)) hrρ), ?_, ?_, ?_, ?_⟩
    · exact (congrArg (fun φ ↦ φ.app _ m) hjι).trans hz₁
    · exact (congrArg (fun φ ↦ φ.app _ m) hρι).trans hz₀
    · have e₁ : ρ ≫ (fullSections p (nerveMap (subIncl FinPtd.semiInert)) P₀).ι ≫
          evalVertex C.total (nerveEquiv.symm (toSub FinPtd.semiInert.{u} (FinPtd.of 1)) :
            (nerve (Sub FinPtd.semiInert.{u})) _⦋0⦌) =
          St.ι ≫ evalVertex C.total (nerveEquiv.symm bottomOne :
            (nerve (Stage O FinPtd.semiInert.{u})) _⦋0⦌) :=
        (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ evalVertex C.total _) hρι).trans
          ((Category.assoc _ _ _).trans (congrArg (St.ι ≫ ·)
            ((pre_evalVertex _ _).trans (congrArg (evalVertex C.total)
              (ComposableArrows.ext₀ rfl))))))
      refine (congrArg (fun φ ↦ φ.app (op ⦋1⦌) (T.app (op ⦋1⦌) (((St : SSet.{u}).σ 0 m,
        SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u}))) : ((St : SSet.{u}) ⊗ Δ[1]) _⦋1⦌))) e₁).trans ?_
      refine (evalVertex_stageReflection T hT m bottomOne).trans ?_
      exact congrArg (fun φ : nerve (Stage O FinPtd.semiInert.{u}) ⟶ C.total ↦ φ.app (op ⦋1⦌)
        (ComposableArrows.mk₁ ((Stage.toTop O FinPtd.semiInert).app bottomOne))) hz
    · exact isUniversalArrow_of_hom_eq hrρ huniv
  -- the comparison with the left Kan extension is invertible
  refine (SSet.isInvertibleEdge_iff_isIso_homMk _).1 ((isInvertibleEdge_iff_edge _).1
    (isInvertibleEdge_of_eq_operadAlgebras (q := C.proj) (commutativeAlgebras_eq p).symm _ ?_))
  let Γ := KanExtension.cone (Stage.IsBottom O FinPtd.semiInert.{u})
    (ComposableArrows.mk₀ ((Stage.top O FinPtd.semiInert.{u}).obj (FinPtd.of 1)))
  have h := isInvertibleEdge_evalVertex_apex (p := p) hp Γ (Z := St) inf_le_left ε
    (hgc _ _ (not_isBottom_top _ _ _)) (hz.symm ▸ hcol) fun A ↦ by
      let ev := (fullSections p (nerveMap (subIncl FinPtd.semiInert)) P₀).ι ≫ evalVertex C.total
        (nerveEquiv.symm A.left : (nerve (Sub FinPtd.semiInert.{u})) _⦋0⦌)
      have e₁ : ρ ≫ ev = St.ι ≫ evalVertex C.total
          (nerveEquiv.symm (Γ.obj (.left A)) : (nerve (Stage O FinPtd.semiInert.{u})) _⦋0⦌) :=
        (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ evalVertex C.total _) hρι).trans
          ((Category.assoc _ _ _).trans (congrArg (St.ι ≫ ·)
            ((pre_evalVertex _ _).trans (congrArg (evalVertex C.total)
              (ComposableArrows.ext₀ rfl))))))
      exact ⟨ev.app _ (ρ.app _ m), (congrArg (fun φ ↦ φ.app _ ε.edge) e₁).symm.trans
        ((congrArg (ev.app _) hε).trans (congrArg Edge.edge (Edge.map_id _ ev)))⟩
  refine Eq.mp (congrArg C.total.IsInvertibleEdge ?_) h
  have e₂ : j ≫ (fullSections p (𝟙 (nerve FinPtd.{u})) P₁).ι ≫
      evalVertex C.total (nerveEquiv.symm (FinPtd.of 1) : (nerve FinPtd.{u}) _⦋0⦌) =
        St.ι ≫ evalVertex C.total (nerveEquiv.symm (Γ.obj (.right 0)) :
          (nerve (Stage O FinPtd.semiInert.{u})) _⦋0⦌) :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ evalVertex C.total _) hjι).trans
      ((Category.assoc _ _ _).trans (congrArg (St.ι ≫ ·)
        ((pre_evalVertex _ _).trans (congrArg (evalVertex C.total)
          (ComposableArrows.ext₀ rfl))))))
  exact (congrArg (fun φ ↦ φ.app (op ⦋1⦌) ε.edge) e₂).symm

end InfinityCat.SectionKan
