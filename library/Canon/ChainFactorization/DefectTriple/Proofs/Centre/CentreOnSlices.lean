/-
A centre is a final pointed action on the slices.
-/
import Canon.ChainFactorization.DefectTriple.Proofs.Centre.Centres

/-!
# Centres restricted to the slices under single cubes

The centre of an algebra over cubes in a tensor-presentable category, restricted to single cubes
and to the families with at most one algebra and one module point, extends to a pointed action on
the arrows of single cubes.  On the arrows out of any one object this is final among the pointed
actions there (Lurie, *Higher algebra*, 5.3.1.30).

## Main results

* `FieldTheoryResults.DefectTriple.exists_isHomTerminal_of_isCentre`
* `FieldTheoryResults.DefectTriple.exists_arrowActions_of_isCentre`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite InfinityCat ChainFactorization FactorizationHomology

noncomputable section

namespace FieldTheoryResults.DefectTriple

/-- The map of a curried section. -/
theorem homVertexEquiv_symm_curried {L O V : SSet.{u}} {q : V ⟶ NFin.{u}}
    {β : O ⊗ NFin.{u} ⟶ NFin.{u}} {M : Set (O _⦋1⦌)}
    {Y : ((ihom L).obj (markedPowers q β M : SSet.{u})).Subcomplex}
    {X : ((ihom (L ⊗ O)).obj V).Subcomplex} (φ : (Y : SSet.{u}) ⟶ (X : SSet.{u}))
    (hφ : uncurry (φ ≫ X.ι) = powerVariables L O _ ≫
      O ◁ (uncurry Y.ι ≫ (markedPowers q β M).ι) ≫ powers.eval q β) (y : (Y : SSet.{u}) _⦋0⦌) :
    (homVertexEquiv _ V).symm (φ.app _ y).1 = lift (snd L O)
      (fst L O ≫ (lift (𝟙 L) (SSet.const y) ≫ uncurry Y.ι) ≫ (markedPowers q β M).ι) ≫
        powers.eval q β := by
  refine (homVertexEquiv_symm_app_eq_lift_comp_uncurry (φ ≫ X.ι) y).trans ?_
  rw [hφ]
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun _ => ?_
  rfl

/-- **A centre restricts to a final pointed action on the single cubes**, if there is one. -/
theorem exists_isHomTerminal_of_isCentre (n : ℕ) {V : SSet.{u}} {q : V ⟶ NFin.{u}}
    [IsSymmetricMonoidal q] (B : (FunTensor (cubeFamilies.proj.{u} n) q : SSet.{u}) _⦋0⦌)
    (hfin : ∃ g, IsHomTerminal (constantActions (cubeFamilies.proj.{u} n) q
      (singleCubes.{u} n).ι ((homVertexEquiv _ V).symm B.1) : SSet.{u}) g)
    {F : (algebraActions (cubeFamilies.proj.{u} n) q B : SSet.{u}) _⦋0⦌}
    (hF : IsCentre (cubeFamilies.proj.{u} n) q B F) :
    ∃ g : (constantActions (cubeFamilies.proj.{u} n) q (singleCubes.{u} n).ι
        ((homVertexEquiv _ V).symm B.1) : SSet.{u}) _⦋0⦌,
      (homVertexEquiv _ V).symm g.1 = ((smallInclusion ≫ nerveMap splitInclusion) ⊗ₘ
        (singleCubes.{u} n).ι) ≫ (homVertexEquiv _ V).symm F.1 ∧
      IsHomTerminal _ g := by
  have hq := IsSymmetricMonoidal.isCoCartesianFibration (p := q)
  have := hq.1
  have := quasicategory_cubeFamilies.{u} n
  have : Quasicategory (singleCubes.{u} n : SSet.{u}) := quasicategory_fullSubcomplex _
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have hp := (isCoCartesianFibration_cubeFamilies.{u} n).1
  have := isSymmetricMonoidal_cubePowers n (inferInstance : IsSymmetricMonoidal q)
  have := (IsSymmetricMonoidal.isCoCartesianFibration
    (p := partPowers.proj (cubeFamilies.proj.{u} n) q (singleCubes.{u} n))).1
  obtain ⟨b, hb, hbB⟩ := exists_partPowers_vertex (E₁ := singleCubes.{u} n)
    ((homVertexEquiv _ V).symm B.1) ((vertex_mem_fullSubcomplex_iff _).1 B.2.2)
  have : Quasicategory (smallSections (partPowers.proj (cubeFamilies.proj.{u} n) q
      (singleCubes.{u} n)) b : SSet.{u}) := quasicategory_relativeSections
  have : Quasicategory (splitSectionsAt (partPowers.proj (cubeFamilies.proj.{u} n) q
      (singleCubes.{u} n)) b : SSet.{u}) := quasicategory_relativeSections
  obtain ⟨φ, hφ, hφi⟩ := exists_splitCurrying_isIso hq hp _ b hb hbB
  obtain ⟨ψ, hψ, hψi⟩ := exists_smallCurrying_isIso hq hp _ b hb hbB
  obtain ⟨i, hi, hie⟩ := exists_cubeActions_isEquivalence n hq B
  have := hie.1
  have := hie.2.1
  -- the centre as a final action of the power on split families
  obtain ⟨w, hw, hwF⟩ : ∃ w : (splitSectionsAt (partPowers.proj (cubeFamilies.proj.{u} n) q
      (singleCubes.{u} n)) b : SSet.{u}) _⦋0⦌, IsStronglyFinal w ∧ φ.app _ w = i.app _ F := by
    have e : φ.app _ ((inv φ).app _ (i.app _ F)) = i.app _ F :=
      (ConcreteCategory.congr_hom (NatTrans.congr_app (IsIso.inv_hom_id φ) _) _ :)
    refine ⟨(inv φ).app _ (i.app _ F), (isStronglyFinal_iff_isHomTerminal _).2
      ((isHomTerminal_iff_of_iso (asIso φ) _).1 ?_), e⟩
    refine (congrArg (IsHomTerminal _) e).mpr ((isStronglyFinal_iff_isHomTerminal _).1
      ((isStronglyFinal_iff_isStronglyInitial_op _).2 (hie.op.isStronglyInitial_app
        ((isStronglyFinal_iff_isStronglyInitial_op _).1
          ((isStronglyFinal_iff_isHomTerminal _).2 hF)))))
  -- its restriction to the small families is final
  obtain ⟨g₀, hg₀⟩ := hfin
  obtain ⟨w₀, hw₀, hw₀s⟩ := exists_isStronglyFinal_splitSectionsAt hb
    ⟨(inv ψ).app _ g₀, (isStronglyFinal_iff_isHomTerminal _).2
      ((isHomTerminal_iff_of_iso (asIso ψ) _).1 ((congrArg (IsHomTerminal _)
        (ConcreteCategory.congr_hom (NatTrans.congr_app (IsIso.inv_hom_id ψ) _) _ :)).mpr hg₀))⟩
  obtain ⟨e⟩ := hw₀.nonempty_edge w
  have hws : IsStronglyFinal ((toSmallSections _ b).app _ w) :=
    hw₀s.of_edge_to ((hw.isInvertibleEdge hw₀ e).map (toSmallSections _ b))
  refine ⟨ψ.app _ ((toSmallSections _ b).app _ w), ?_,
    (isHomTerminal_iff_of_iso (asIso ψ) _).2 ((isStronglyFinal_iff_isHomTerminal _).1 hws)⟩
  have hsmall : lift (𝟙 _) (SSet.const ((toSmallSections _ b).app _ w)) ≫
      uncurry (smallSections _ b).ι = smallInclusion.{u} ≫
        lift (𝟙 _) (SSet.const w) ≫ uncurry (splitSectionsAt _ b).ι :=
    lift_restrictSections _ _ _ _ _ _ _
  have hF₁ : (homVertexEquiv _ V).symm (φ.app _ w).1 =
      splitPartInclusion (singleCubes.{u} n) ≫ (homVertexEquiv _ V).symm F.1 := by
    have e : (φ.app _ w).1 =
        ((MonoidalClosed.pre (splitPartInclusion (singleCubes.{u} n))).app V).app _ F.1 :=
      (congrArg Subtype.val hwF).trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app hi (op ⦋0⦌)) F :)
    rw [e, homVertexEquiv_symm_pre_app]
  rw [homVertexEquiv_symm_curried φ hφ w] at hF₁
  rw [homVertexEquiv_symm_curried ψ hψ, hsmall]
  refine (congrArg (smallInclusion.{u} ▷ (singleCubes.{u} n : SSet.{u}) ≫ ·) hF₁).trans ?_
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun _ => ?_
  rfl

open SliceActions Squares

variable {d : ℕ}

/-- Pointed actions on arrows restrict to the slice under an object. -/
theorem exists_restrictToSlice {V : SSet.{1}} {q : V ⟶ NFin.{1}}
    (B : (cubeFamilies.{1} d : SSet.{1}) ⟶ V) (σ : (Δ[0] : SSet.{1}) ⟶ Targets d) :
    ∃ R : (arrowActions (cubeFamilies.proj.{1} d) q (singleCubes.{1} d).ι B : SSet.{1}) ⟶
        (actionsOn q B (altSlice.forget (σ ≫ 𝟙 _)) : SSet.{1}),
      ∀ y, lift (𝟙 _) (SSet.const (R.app _ y)) ≫ uncurry (Subcomplex.ι _) =
        nerve SmallFamily.{1} ◁ cellArrows (𝟙 _) σ ≫
          lift (𝟙 _) (SSet.const y) ≫ uncurry (Subcomplex.ι _) := by
  have := quasicategory_cubeFamilies.{1} d
  have hp := (isCoCartesianFibration_cubeFamilies.{1} d).1
  rw [arrowActions, pointedActions_comp]
  refine ⟨restrictSections (nerve SmallFamily.{1} ◁ cellArrows (𝟙 _) σ) ?_ (cellArrows (𝟙 _) σ)
    ?_ ?_ fun g _ hg => isPointedAction_cellArrows hp σ hg,
    fun y => lift_restrictSections _ _ _ _ _ _ _⟩
  · rw [← MonoidalCategory.whiskerLeft_comp_assoc, cellArrows_π]
  · exact SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl
  · rw [← Category.assoc, cellArrows_π]

/-- The map of an action restricted to the constant arrows. -/
theorem lift_restrictToConstants {E O V : SSet.{1}} (p : E ⟶ NFin.{1}) (q : V ⟶ NFin.{1})
    (t : O ⟶ E) (B : E ⟶ V) (y : (arrowActions p q t B : SSet.{1}) _⦋0⦌) :
    lift (𝟙 _) (SSet.const ((restrictToConstants p q t B).app _ y)) ≫
        uncurry (constantActions p q t B).ι =
      nerve SmallFamily.{1} ◁ arrowsFrom.idArrow (𝟙 O) ≫
        lift (𝟙 _) (SSet.const y) ≫ uncurry (arrowActions p q t B).ι := by
  rw [← const_comp, ← lift_whiskerLeft_assoc, whiskerLeft_restrictToConstants,
    lift_whiskerRight_assoc, Category.id_comp, comp_lift_assoc, Category.comp_id, comp_const]

/-- **A centre extends to a pointed action on arrows that is final on the slices.** -/
theorem exists_arrowActions_of_isCentre {κ : Cardinal.{0}}
    {C : SymmetricMonoidalInfinityCategory.{1}} (hC : C.IsTensorPresentable κ)
    (B : (FunTensor (cubeFamilies.proj.{1} d) C.proj : SSet.{1}) _⦋0⦌)
    {F : (algebraActions (cubeFamilies.proj.{1} d) C.proj B : SSet.{1}) _⦋0⦌}
    (hF : IsCentre (cubeFamilies.proj.{1} d) C.proj B F) :
    ∃ y : (arrowActions (cubeFamilies.proj.{1} d) C.proj (singleCubes.{1} d).ι
        ((homVertexEquiv _ _).symm B.1) : SSet.{1}) _⦋0⦌,
      nerve SmallFamily.{1} ◁ arrowsFrom.idArrow (𝟙 _) ≫ (homVertexEquiv _ _).symm y.1 =
        ((smallInclusion ≫ nerveMap splitInclusion) ⊗ₘ (singleCubes.{1} d).ι) ≫
          (homVertexEquiv _ _).symm F.1 ∧
      ∀ σ : (Δ[0] : SSet.{1}) ⟶ Targets d,
        ∃ z : (actionsOn C.proj ((homVertexEquiv _ _).symm B.1) (altSlice.forget (σ ≫ 𝟙 _)) :
            SSet.{1}) _⦋0⦌,
          (homVertexEquiv _ _).symm z.1 =
            nerve SmallFamily.{1} ◁ cellArrows (𝟙 _) σ ≫ (homVertexEquiv _ _).symm y.1 ∧
          IsHomTerminal _ z := by
  have := quasicategory_cubeFamilies.{1} d
  have : Quasicategory (Targets d) := quasicategory_fullSubcomplex _
  have hp := (isCoCartesianFibration_cubeFamilies.{1} d).1
  have hq : InfinityCat.IsSymmetricMonoidal C.proj := C.isSymmetricMonoidal
  have := hq.isCoCartesianFibration.1
  have : Quasicategory NFin.{1} := inferInstanceAs (Quasicategory (nerve FinPtd.{1}))
  have hB := (vertex_mem_fullSubcomplex_iff _).1 B.2.2
  have hext := membersExtend hq hB
  obtain ⟨z, hz, hpull⟩ := exists_finalSlices hq hB (isStronglyFinal_iff_fine hq hB)
    (exists_isStronglyFinal_of_fine hq hB) (isStronglyFinal_iff_members hq hB hext)
    (exists_isStronglyFinal_members hq hB hext) (exists_isStronglyFinal_singleCube hC hB)
  obtain ⟨y₀, hy₀, hy₀z⟩ := exists_final_pointedActions hp hq.isCoCartesianFibration.1 _ hB.1 z hz
    hpull
  have : Quasicategory (arrowActions (cubeFamilies.proj.{1} d) C.proj (singleCubes.{1} d).ι
      ((homVertexEquiv _ _).symm B.1) : SSet.{1}) := quasicategory_relativeSections
  have : Quasicategory (constantActions (cubeFamilies.proj.{1} d) C.proj (singleCubes.{1} d).ι
      ((homVertexEquiv _ _).symm B.1) : SSet.{1}) := quasicategory_relativeSections
  let R := restrictToConstants (cubeFamilies.proj.{1} d) C.proj (singleCubes.{1} d).ι
    ((homVertexEquiv _ _).symm B.1)
  have hR₀ := isHomTerminal_restrictToConstants hp (fun _ he => hB.2 _ he)
    ((isStronglyFinal_iff_isHomTerminal y₀).1 hy₀)
  obtain ⟨g, hgF, hg⟩ := exists_isHomTerminal_of_isCentre d B ⟨_, hR₀⟩ hF
  -- a section of the restriction through the final action
  have : Mono (SSet.const (R.app _ y₀) : (Δ[0] : SSet.{1}) ⟶ _) :=
    stdSimplex.isTerminalObj₀.mono_from _
  obtain ⟨s, hs, hsR⟩ := exists_lift_of_rlp_mono (rlp_restrictToConstants hp fun _ he => hB.2 _ he)
    (SSet.const (R.app _ y₀) : (Δ[0] : SSet.{1}) ⟶ _) (SSet.const y₀) (𝟙 _) (by
      rw [const_comp, Category.comp_id])
  have hs₀ : s.app _ (R.app _ y₀) = y₀ :=
    (congrArg (s.app _) (InfinityCat.const_app_vertex (X := (Δ[0] : SSet.{1})) _
      (stdSimplex.obj₀Equiv.symm 0))).symm.trans ((ConcreteCategory.congr_hom
        (NatTrans.congr_app hs (op ⦋0⦌)) _).trans (InfinityCat.const_app_vertex _ _))
  obtain ⟨e⟩ := ((isStronglyFinal_iff_isHomTerminal _).2 hR₀).nonempty_edge g
  have he := ((isStronglyFinal_iff_isHomTerminal _).2 hg).isInvertibleEdge
    ((isStronglyFinal_iff_isHomTerminal _).2 hR₀) e
  refine ⟨s.app _ g, ?_, fun σ => ?_⟩
  · rw [← hgF]
    have hRs : R.app _ (s.app _ g) = g :=
      (ConcreteCategory.congr_hom (NatTrans.congr_app hsR (op ⦋0⦌)) g :)
    refine Eq.trans ?_ (congrArg (fun v => (homVertexEquiv _ _).symm v.1) hRs)
    exact (congrArg (_ ≫ ·) (homVertexEquiv_symm_app_eq_lift_comp_uncurry
      (Subcomplex.ι _) (s.app _ g))).trans ((lift_restrictToConstants _ _ _ _ _).symm.trans
        (homVertexEquiv_symm_app_eq_lift_comp_uncurry (Subcomplex.ι _) (R.app _ (s.app _ g))).symm)
  · obtain ⟨Rσ, hRσ⟩ := exists_restrictToSlice (q := C.proj) ((homVertexEquiv _ _).symm B.1) σ
    have : Quasicategory (actionsOn C.proj ((homVertexEquiv _ _).symm B.1)
      (altSlice.forget (σ ≫ 𝟙 (Targets d))) : SSet.{1}) := quasicategory_relativeSections
    refine ⟨Rσ.app _ (s.app _ g), ?_, ?_⟩
    · refine (homVertexEquiv_symm_app_eq_lift_comp_uncurry (Subcomplex.ι _) _).trans ((hRσ _).trans
        (congrArg (_ ≫ ·) (homVertexEquiv_symm_app_eq_lift_comp_uncurry (Subcomplex.ι _) _).symm))
    · have hz₀ : Rσ.app _ (s.app _ (R.app _ y₀)) = z σ := by
        rw [hs₀]
        exact relativeSections_ext ((hRσ y₀).trans (hy₀z σ))
      refine (isStronglyFinal_iff_isHomTerminal _).1
        (IsStronglyFinal.of_edge_to ?_ (he.map (s ≫ Rσ)))
      exact (congrArg IsStronglyFinal hz₀).mpr (hz σ)

end FieldTheoryResults.DefectTriple

end
