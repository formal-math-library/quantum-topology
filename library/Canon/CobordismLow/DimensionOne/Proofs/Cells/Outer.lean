import Canon.CobordismLow.DimensionOne.Proofs.Cells.Extends
import Canon.CobordismLow.DimensionOne.Proofs.Cells.OuterBoundary

/-!
# Extending over outer stages

The outer cells of a stage are glued to the earlier families along their boundaries, whose parts
at the last vertex are one of the two pairing data.  Over maps whose restrictions to both data
are universal pairings the class of the stage therefore extends.

## Main results

* `CobordismLow.DimensionOne.Cells.extendsOn_outerClass`: the outer stages extend.
-/

open CategoryTheory Simplicial Opposite Limits HigherCat
open Canon (mapSpace)

namespace CobordismLow.DimensionOne.Cells

open Local

open Lists

variable {n c : ℕ} {G : Diagram}

/-- The map of the sum of the outer cells of a stage. -/
noncomputable def outerCellsMap (n c : ℕ) :
    sigmaDiagram (fun _ : Parent n c (c + 1) ↦ (outerCell c).toDiagram) ⟶ listsDiagram :=
  sigmaDesc fun p ↦ outerMap p.outerTop p.outerBottom p.outerTop_face

/-- The outer cells land in the image of the cells of families with the earlier ones. -/
theorem mem_cellRange_outerCellsMap {d : Index} {l : SimplexCategoryᵒᵖ}
    (z : ((sigmaDiagram fun _ : Parent n c (c + 1) ↦ (outerCell c).toDiagram).obj d).obj l) :
    (cellRange (outerCellMap n c) (stageBelow (mkStage n (c + 1) (c + 1)))).Mem
      (((outerCellsMap n c).app d).app l z) :=
  Or.inr ⟨⟨z.1, ((outerCellIso c).hom.app d).app l z.2⟩, rfl⟩

/-- The image of the outer cells is glued to the earlier families along their old part. -/
theorem isPushout_outerCellsMap (n c : ℕ)
    (h : (stageBelow (mkStage n (c + 1) (c + 1))).sub ≤
      cellRange (outerCellMap n c) (stageBelow (mkStage n (c + 1) (c + 1)))) :
    IsPushout (Sub.lift ((Sub.preimage (outerCellsMap n c)
        (stageBelow (mkStage n (c + 1) (c + 1))).sub).ι ≫ outerCellsMap n c)
        (stageBelow (mkStage n (c + 1) (c + 1))).sub fun z ↦ z.2)
      (Sub.preimage (outerCellsMap n c) (stageBelow (mkStage n (c + 1) (c + 1))).sub).ι
      (Sub.homOfLE h) (Sub.lift (outerCellsMap n c) _ mem_cellRange_outerCellsMap) := by
  refine Sub.isPushout_attach _ _ mem_cellRange_outerCellsMap (fun {d l} z hz ↦ hz.imp id ?_)
    fun {d l} x y hx _ e ↦ ?_
  · rintro ⟨⟨p, u⟩, rfl⟩
    exact ⟨⟨p, ((outerCellIso c).inv.app d).app l u⟩, rfl⟩
  · have hxy := (isCellOf_outerCellMap n c).eq_of_hom
      ⟨x.1, ((outerCellIso c).hom.app d).app l x.2⟩ ⟨y.1, ((outerCellIso c).hom.app d).app l y.2⟩
      hx (eqToHom (congrArg (fun t : ComposableArrows (listsCat.obj d) l.unop.len ↦ t.obj 0) e))
    obtain ⟨p, u⟩ := x
    obtain ⟨q, v⟩ := y
    obtain ⟨rfl, huv⟩ := Sigma.mk.inj_iff.1 hxy
    exact congrArg (Sigma.mk p) (Subtype.ext (congrArg Subtype.val (eq_of_heq huv) :))

/-- The class of an outer stage extends over maps whose restrictions to the two pairing data are
universal. -/
theorem extendsOn_outerClass (hG : IsTarget G)
    {P : (mapSpace baseClass.sub.toDiagram G) _⦋0⦌ → Prop}
    (hP : ∀ q, P q → IsUniversalPairing ((mapSpace.precomp capDatum G).app _ q) ∧
      IsUniversalPairing ((mapSpace.precomp capStrandDatum G).app _ q))
    (h₀ : baseClass.sub ≤ (stageBelow (mkStage n (c + 1) (c + 1))).sub) :
    ExtendsOn P h₀ (FamilyClass.sub_mono (stageBelow_le_outerClass n c)) := by
  let V := (stageBelow (mkStage n (c + 1) (c + 1))).sub
  have hVR : V ≤ cellRange (outerCellMap n c) (stageBelow (mkStage n (c + 1) (c + 1))) :=
    fun _ _ _ hz ↦ Or.inl hz
  refine (ExtendsOn.of_attach (isPushout_outerCellsMap n c hVR)
    (CellExtendsOn.sigma _ _ fun p ↦ ?_)).trans (ExtendsOn.of_isLocal hG _
      (isLocal_range_le (isCellOf_outerCellMap n c)))
  intro A B i _ u v e hv
  have hc : 0 < c := by
    obtain ⟨r, -, -, hne, -, hb⟩ := p.exists_turns
    obtain ⟨s, hs⟩ := List.exists_mem_of_ne_nil r hne
    have := hb s hs
    omega
  let Z := Sub.preimage (sigmaι p) (Sub.preimage (outerCellsMap n c) V)
  let ψ : Z.toDiagram ⟶ V.toDiagram :=
    sigmaPart (Sub.preimage (outerCellsMap n c) V) p ≫
      Sub.lift ((Sub.preimage (outerCellsMap n c) V).ι ≫ outerCellsMap n c) V fun z ↦ z.2
  let b : (outerBoundary c).toDiagram ⟶ Z.toDiagram :=
    Sub.lift (Sub.homOfLE (outerBoundary_le_outerCell c)) Z fun z ↦
      (mem_stageBelow_outerFamily_iff p (isOuter_iff.1 (mem_outerPart.1 z.2).1)).2 z.2
  let f : Z.toDiagram ⟶ (outerBoundary c).toDiagram :=
    Sub.lift (Z.ι ≫ (outerCell c).ι) (outerBoundary c) fun z ↦
      (mem_stageBelow_outerFamily_iff p (isOuter_iff.1 (mem_outerPart.1 z.1.2).1)).1 z.2
  have hb : b ≫ Z.ι = Sub.homOfLE (outerBoundary_le_outerCell c) := rfl
  have hf : Z.ι = f ≫ Sub.homOfLE (outerBoundary_le_outerCell c) := rfl
  have hfb : f ≫ b = 𝟙 _ := rfl
  obtain ⟨t, ht⟩ : ∃ t : B ⟶ mapSpace (outerBoundary c).toDiagram G,
      t = v ≫ mapSpace.precomp (b ≫ ψ) G := ⟨_, rfl⟩
  have htriv := rlp_restrict_outerCell hG hc t fun x ↦ by
    obtain ⟨P₀, E₀, hcases, hP₀, hE₀⟩ := p.exists_datum
    have key : ∀ (D : (outerCell 0).toDiagram ⟶ baseClass.sub.toDiagram)
        (hPU : E₀.pull some (Lists.faceMap (Fin.last (0 + 1))) = P₀.pull foldLabels OrderHom.id),
        D ≫ baseClass.sub.ι = outerMap E₀ P₀ hPU →
        IsUniversalPairing ((mapSpace.precomp D G).app _
          ((mapSpace.precomp (Sub.homOfLE h₀) G).app _ (v.app _ x))) →
        ∃ q, IsUniversalPairing q ∧
          (mapSpace.precomp (Sub.homOfLE (outerBase_le_outerBoundary hc)) G).app _ (t.app _ x) =
            (mapSpace.precomp (collapse c _) G).app _ q := fun D hPU hD hq ↦ by
      refine ⟨_, hq, ?_⟩
      have e' : Sub.homOfLE (outerBase_le_outerBoundary hc) ≫ b ≫ ψ =
          collapse c _ ≫ D ≫ Sub.homOfLE h₀ := by
        rw [← cancel_mono V.ι]
        simp only [Category.assoc]
        rw [show Sub.homOfLE h₀ ≫ V.ι = baseClass.sub.ι from rfl, hD]
        ext d l z
        exact congrArg (fun F : listsCat.obj d ↦ (Functor.const (Fin (l.unop.len + 1))).obj F)
          (outerFamily_collapse p hP₀ hE₀ z.2)
      have e'' := congrArg (fun a ↦ (mapSpace.precomp a G).app _ (v.app _ x)) e'
      simp only [Canon.mapSpace.precomp_comp, NatTrans.comp_app, ConcreteCategory.comp_apply] at e''
      simp only [ht, Canon.mapSpace.precomp_comp, NatTrans.comp_app, ConcreteCategory.comp_apply]
      exact e''
    rcases hcases with hcases | hcases <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj hcases
    · exact key capDatum capTop_face capDatum_ι (hP _ (hv x)).1
    · exact key capStrandDatum strandTop_face capStrandDatum_ι (hP _ (hv x)).2
  have hu : u ≫ mapSpace.precomp (Sub.homOfLE (outerBoundary_le_outerCell c)) G = i ≫ t := by
    rw [← hb, Canon.mapSpace.precomp_comp, ← Category.assoc, e]
    simp only [ht, Category.assoc, Canon.mapSpace.precomp_comp, ψ, Z]
    rfl
  have := htriv i (inferInstanceAs (Mono i))
  have sq : CommSq (pullback.lift u i hu) i
      (pullback.snd (mapSpace.precomp (Sub.homOfLE (outerBoundary_le_outerCell c)) G) t) (𝟙 B) :=
    ⟨by rw [pullback.lift_snd, Category.comp_id]⟩
  refine ⟨sq.lift ≫ pullback.fst _ _, by rw [sq.fac_left_assoc, pullback.lift_fst], ?_⟩
  change _ ≫ mapSpace.precomp Z.ι G = v ≫ mapSpace.precomp ψ G
  rw [hf, Canon.mapSpace.precomp_comp, Category.assoc, pullback.condition_assoc,
    sq.fac_right_assoc, Category.id_comp, ht, Category.assoc, ← Canon.mapSpace.precomp_comp,
    ← Category.assoc f, hfb, Category.id_comp]

end CobordismLow.DimensionOne.Cells
