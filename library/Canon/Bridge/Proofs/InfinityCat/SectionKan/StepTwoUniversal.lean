import Canon.Bridge.Proofs.InfinityCat.SectionKan.StepTwo
import Canon.Bridge.Proofs.InfinityCat.SectionKan.UnitAtVertex
import Canon.Lemmas.InfinityCat.EdgeFields
import Canon.Lemmas.InfinityCat.InitialOverEdge
import Canon.Lemmas.InfinityCat.SectionKan.StageComponents
import Canon.Lemmas.InfinityCat.UniversalArrowIsomorphism

/-!
# A section free on the cospan gives a universal arrow to evaluation

In the setting of free extensions from an object `o` to the wide subcategory, let a section over
the pointed stage send the arrows in `I` at time `1` to coCartesian edges.  If its restriction to
the low part is free on the cospan, it agrees with the free extension of its value at time `0`, so
its part at time `1` receives a universal arrow from that value, which is the value of the
section at the map to time `1` (Lurie, *Higher algebra*, Section 3.1.3).

## Main results

* `InfinityCat.SectionKan.IsPointedPair.exists_isUniversalArrow_evalSub`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

namespace InfinityCat.SectionKan

variable {B : Type u} [Category.{0} B] {W I : MorphismProperty B} [W.IsMultiplicative]
  {X : SSet.{u}} {p : X ⟶ nerve B} {o z : B}

/-- **A section free on the cospan gives a universal arrow to evaluation at `o`.** -/
theorem IsPointedPair.exists_isUniversalArrow_evalSub (hP : IsPointedPair W o z)
    (hp : IsCoCartesianFibration p)
    (hfin : ∀ x : X _⦋0⦌, p.app _ x = nerveEquiv.symm z → IsFinalOver p x)
    (hzero : ∃ x : X _⦋0⦌, p.app _ x = nerveEquiv.symm z)
    (hcol : ∀ d : nerve LowEnd.{u} ⟶ (fibre p (nerveEquiv.symm o) : SSet.{u}),
      ∃ F, nerveMap (Join.inclLeft LowEnd.{u} (Fin 1)) ≫ F = d ∧
        NerveCone.IsColimitOver (Limits.terminal.from _) F)
    (hcell : HasSegalCells W I p o z)
    (hext : ∀ a, ∃ m, (restrictToLow W I p o z).app (op ⦋0⦌) m = a ∧
      IsInitialOver (restrictToLow W I p o z) m)
    (t : nerve (Pointed W o) ⟶ X) (htp : t ≫ p = nerveMap (pointedProj W o))
    (htop : homVertexEquiv _ X (nerveMap (Stage.top _ _) ≫ t) ∈
      cartesianCondition p (nerveMap (subIncl W)) I)
    (hfree : hP.IsFreeOnCospan p (nerveMap (lowProj W o z)) (nerveMap (isLow W o z).ι ≫ t)) :
    ∃ (d : (fullSections p (nerveMap (subIncl W))
          (cartesianCondition p (nerveMap (subIncl W)) I) : SSet.{u}) _⦋0⦌)
      (c : (fibre p (nerveEquiv.symm ((subIncl W).obj (toSub W o))) : SSet.{u}) _⦋0⦌)
      (e : Edge c ((evalSub W I p (toSub W o)).app _ d)),
      d.1 = homVertexEquiv _ X (nerveMap (Stage.top _ _) ≫ t) ∧
        c.1 = t.app (op ⦋0⦌) (nerveEquiv.symm hP.bottomObj.obj) ∧
        e.edge.1 = t.app (op ⦋1⦌)
          (ComposableArrows.mk₁ ((Stage.toTop _ _).app hP.bottomObj.obj)) ∧
        IsUniversalArrow (evalSub W I p (toSub W o)) e := by
  have := hp.1
  let O : Sub W → Prop := fun b ↦ (subIncl W).obj b = o
  let P₁ := cartesianCondition p (nerveMap (subIncl W)) I
  let b₀ : (nerve (Stage.Bottom O (identities (Sub W)))) _⦋0⦌ := nerveEquiv.symm hP.bottomObj
  have hA := quasicategory_fullSections p (nerveMap (bottomProj W o ⋙ subIncl W)) Set.univ
  have hB := quasicategory_fullSections p (nerveMap (subIncl W)) P₁
  have hC : Quasicategory (fibre p (nerveEquiv.symm o) : SSet.{u}) := quasicategory_fibre _ _
  have := quasicategory_fullSections p (nerveMap (Stage.proj O (identities (Sub W)) ⋙ subIncl W))
    (stageCondition Set.univ P₁)
  obtain ⟨j, r, T, hjι, hrι, hr, hT₀, hT₁, hTj, hrT, hT⟩ := exists_stageReflection
    (O := O) (W := identities (Sub W)) p (nerveMap (subIncl W)) P₁ (stageCondition Set.univ P₁)
    (fun _ h _ ↦ h.2)
    (fun s hs _ ↦ ⟨trivial, by
      show _ ∈ P₁
      refine (congrArg (· ∈ P₁) ?_).mpr hs
      exact (homVertexEquiv (nerve (Sub W)) X).symm.injective (by
        rw [homVertexEquiv_symm_pre_app, homVertexEquiv_symm_pre_app, ← Category.assoc,
          show nerveMap (Stage.top O (identities (Sub W))) ≫
            nerveMap (Stage.proj O (identities (Sub W))) = 𝟙 (nerve (Sub W)) from rfl,
          Category.id_comp])⟩)
  let ρ := restrictBottom (O := O) (W := identities (Sub W)) p (subIncl W) Set.univ P₁
  let St : ((ihom (nerve (Pointed W o))).obj X).Subcomplex := pointedSections W I p o
  have hρι : ρ ≫ (fullSections p (nerveMap (bottomProj W o ⋙ subIncl W)) Set.univ).ι =
      St.ι ≫ (MonoidalClosed.pre (nerveMap (Stage.bottom O (identities (Sub W))))).app X :=
    restrict_ι _ _ _
  choose g hg hgi using hP.exists_isInitialOver_restrictBottom hp hfin hzero hcol hext
  obtain ⟨m, hm⟩ := exists_pointedSections_vertex hp t htp htop
  have hres : restrictToLow W I p o z ≫ (fullSections p _ Set.univ).ι =
      (pointedSections W I p o).ι ≫ (MonoidalClosed.pre (nerveMap (isLow W o z).ι)).app X :=
    restrict_ι _ _ _
  have hlow : (homVertexEquiv _ X).symm ((restrictToLow W I p o z).app _ m).1 =
      nerveMap (isLow W o z).ι ≫ t := by
    refine (congrArg (homVertexEquiv _ X).symm (congrArg
      (fun φ : (pointedSections W I p o : SSet.{u}) ⟶ _ ↦ φ.app (op ⦋0⦌) m) hres)).trans ?_
    exact (homVertexEquiv_symm_pre_app (nerveMap (isLow W o z).ι) m.1).trans
      (congrArg (nerveMap (isLow W o z).ι ≫ ·) hm)
  have hmi : IsInitialOver ρ m := hP.isInitialOver_restrictBottom hfin m
    (isInitialOver_restrictToLow hP hp hfin hcell m)
    ((congrArg (hP.IsFreeOnCospan p (nerveMap (lowProj W o z))) hlow).mpr hfree)
  have H₀ : ι₀ ≫ T ≫ ρ = ρ :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ ρ) hT₀).trans (Category.id_comp ρ))
  have H₁ : ι₁ ≫ T ≫ ρ = j ≫ r ≫ ρ :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ ρ) hT₁).trans (Category.assoc _ _ _))
  have huniv := isUniversalArrow_componentEdge (A := ⟨_, hA⟩) (B := ⟨_, hB⟩) ρ j r T g hg hgi hr
    hT₀ hT₁ hTj hrT H₀ H₁ m fun ε hε ↦ by
      have h := (hgi (ρ.app _ m)).isInvertibleEdge hmi ε
        ((Edge.InvStruct.invStructId (ρ.app _ m)).ofEq hε.symm)
      exact (SSet.isInvertibleEdge_iff_isIso_homMk _).1
        ((isInvertibleEdge_iff_edge _).1 (((isInvertibleEdge_iff_edge ε).2 h).map j))
  obtain ⟨f, hf⟩ := hP.exists_iso_fibre (p := p)
  -- restriction to time `0` followed by evaluation is evaluation
  have e₁ : ρ ≫ f.hom ≫ (fibre p (nerveEquiv.symm o)).ι =
      St.ι ≫ evalVertex X (nerveEquiv.symm hP.bottomObj.obj : (nerve (Pointed W o)) _⦋0⦌) :=
    (congrArg (ρ ≫ ·) hf).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ evalVertex X b₀) hρι).trans ((Category.assoc _ _ _).trans
        (congrArg (St.ι ≫ ·) ((pre_evalVertex _ _).trans (congrArg (evalVertex X)
          (ComposableArrows.ext₀ rfl)))))))
  have e₂ : (r ≫ ρ) ≫ f.hom = evalSub W I p (toSub W o) := by
    refine (cancel_mono (fibre p (nerveEquiv.symm o)).ι).1 ?_
    refine (Category.assoc _ _ _).trans ((Category.assoc _ _ _).trans
      ((congrArg (r ≫ ·) e₁).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ evalVertex X _) hrι).trans ((Category.assoc _ _ _).trans ?_)))))
    refine Eq.trans ?_ (evalSub_ι (toSub W o)).symm
    exact congrArg (_ ≫ ·) ((pre_evalVertex _ _).trans (congrArg (evalVertex X)
      (ComposableArrows.ext₀ rfl)))
  refine ⟨j.app _ m, f.hom.app _ (ρ.app _ m),
    ((componentEdge (T ≫ ρ) H₀ H₁ m).map f.hom).ofEq rfl
      (congrArg (fun φ ↦ φ.app _ (j.app _ m)) e₂), ?_, ?_, ?_, ?_⟩
  · refine (congrArg (fun φ ↦ φ.app _ m) hjι).trans ((homVertexEquiv _ X).symm.injective ?_)
    exact (homVertexEquiv_symm_pre_app (nerveMap (Stage.top O (identities (Sub W)))) m.1).trans
      ((congrArg (nerveMap (Stage.top O (identities (Sub W))) ≫ ·) hm).trans
        (Equiv.symm_apply_apply _ _).symm)
  · refine (congrArg (fun φ ↦ φ.app _ m) e₁).trans ?_
    refine (congrArg ((evalVertex X _).app _)
      ((homVertexEquiv _ X).apply_symm_apply m.1).symm).trans ?_
    exact (evalVertex_homVertexEquiv _ _).trans
      (congrArg (fun φ : nerve (Pointed W o) ⟶ X ↦ φ.app (op ⦋0⦌)
        (nerveEquiv.symm hP.bottomObj.obj)) hm)
  · refine (congrArg (fun φ ↦ φ.app (op ⦋1⦌) (T.app (op ⦋1⦌) (((St : SSet.{u}).σ 0 m,
      SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u}))) : ((St : SSet.{u}) ⊗ Δ[1]) _⦋1⦌))) e₁).trans ?_
    refine (evalVertex_stageReflection T hT m hP.bottomObj.obj).trans ?_
    exact congrArg (fun φ : nerve (Pointed W o) ⟶ X ↦ φ.app (op ⦋1⦌)
      (ComposableArrows.mk₁ ((Stage.toTop O (identities (Sub W))).app hP.bottomObj.obj))) hm
  · exact IsUniversalArrow.of_isos (D := (fullSections p (nerveMap (subIncl W)) P₁ : SSet.{u}))
      (Iso.refl _) f ((Category.id_comp _).trans e₂.symm) huniv _
        ((edgeSimplex_ofEq _ _ _).trans (Edge.map_edge _ _))

end InfinityCat.SectionKan
