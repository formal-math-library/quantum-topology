import Canon.CobordismLow.DimensionOne.Proofs.Lists.Rename
import Canon.CobordismLow.DimensionTwo.Proofs.Slices.ElbowLists

/-!
# The upper elbow is a good pairing

With a colour that does not turn, the upper elbow and its two ends are a pairing among the open
framed curves, whose lists are the pairing of lists up to a permutation of the names.  The open
framed bordisms are the lists, so every theory of coloured curves restricts along the upper elbow
to a good pairing.

## Main definitions

* `CobordismLow.Slices.lineOpenPairing`: the upper elbow among the open curves.

## Main results

* `CobordismLow.Slices.lineOpenPairing_toListBord`: its lists are a renamed pairing of lists.
* `CobordismLow.Slices.isGoodPairing_precomp_linePairing`: its values are good pairings with any
  colours along it; `isGoodPairing_capUpperPairing`: with those of the cap.
-/

open CategoryTheory Limits Simplicial Opposite Set Canon.Bordism HigherCat
open CobordismLow.DimensionOne (openBord openFieldBord openFieldι toListBord)

noncomputable section

namespace CobordismLow.Slices

/-- No point among the open curves. -/
abbrev openUnitVertex :
    ((openFieldBord (colouredFrameType ℝ)).obj (DimensionOne.Index.mk 0 0)) _⦋0⦌ :=
  ⟨lineUnitVertex, hasNoCompactPiece_lineElbow.reindex _ _ _⟩

/-- **The upper elbow, as a map out of the diagram of a pairing to the open curves.** -/
def lineOpenPairing : DimensionOne.dualBase ⟶ openFieldBord (colouredFrameType ℝ) :=
  pushout.desc (elementMap openArrowVertex)
    (coprod.desc (elementMap openEndsVertex) (elementMap openUnitVertex))
    (coprod.hom_ext
      ((coprod.inl_desc_assoc _ _ _).trans ((corepMap_elementMap _ _).trans
        ((congrArg elementMap (Subtype.ext map_lineElbow_source)).trans
          ((corepMap_elementMap _ _).symm.trans ((congrArg (_ ≫ ·) (coprod.inl_desc _ _).symm).trans
            (coprod.inl_map_assoc _ _ _).symm)))))
      ((coprod.inr_desc_assoc _ _ _).trans ((corepMap_elementMap _ _).trans
        ((congrArg elementMap (Subtype.ext map_lineElbow_target)).trans
          ((corepMap_elementMap _ _).symm.trans ((congrArg (_ ≫ ·) (coprod.inr_desc _ _).symm).trans
            (coprod.inr_map_assoc _ _ _).symm))))))

/-- The pairing among the open curves is the pairing. -/
theorem lineOpenPairing_openFieldι :
    lineOpenPairing ≫ openFieldι (colouredFrameType ℝ) = linePairing := by
  have e₁ : pushout.inr _ _ ≫ lineOpenPairing =
      coprod.desc (elementMap openEndsVertex) (elementMap openUnitVertex) :=
    pushout.inr_desc _ _ _
  have e₂ : pushout.inr _ _ ≫ linePairing =
      coprod.desc (elementMap lineEndsVertex) (elementMap lineUnitVertex) :=
    pushout.inr_desc _ _ _
  refine pushout.hom_ext ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      (pushout.inl_desc _ _ _)).trans ((Local.elementMap_comp _ _).trans
        (pushout.inl_desc _ _ _).symm)))
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) e₁).trans (Eq.trans ?_ e₂.symm)))
  refine coprod.hom_ext ?_ ?_
  · exact (coprod.inl_desc_assoc _ _ _).trans
      ((Local.elementMap_comp _ _).trans (coprod.inl_desc _ _).symm)
  · exact (coprod.inr_desc_assoc _ _ _).trans
      ((Local.elementMap_comp _ _).trans (coprod.inr_desc _ _).symm)

open scoped Classical in
/-- A permutation of the names taking those of the pairing of lists to those of the elbow. -/
def elbowNames : DimensionOne.Lists.Name ≃ DimensionOne.Lists.Name :=
  (Equiv.swap DimensionOne.Lists.posName (sideName true)).trans
    (Equiv.swap (Equiv.swap DimensionOne.Lists.posName (sideName true)
      DimensionOne.Lists.negName) (sideName false))

/-- The permutation at the two names of the pairing. -/
theorem elbowNames_apply :
    elbowNames DimensionOne.Lists.posName = sideName true ∧
      elbowNames DimensionOne.Lists.negName = sideName false := by
  classical
  refine ⟨?_, Equiv.swap_apply_left _ _⟩
  simp only [elbowNames, Equiv.trans_apply, Equiv.swap_apply_left]
  refine Equiv.swap_apply_of_ne_of_ne (fun h ↦ DimensionOne.Lists.posName_ne_negName ?_)
    fun h ↦ Bool.true_eq_false.mp (sideName_injective h)
  exact (Equiv.swap DimensionOne.Lists.posName (sideName true)).injective
    ((Equiv.swap_apply_left _ _).trans h)

open DimensionOne.Lists in
/-- **The lists of the upper elbow are the pairing of lists**, with the names changed. -/
theorem lineOpenPairing_toListBord :
    lineOpenPairing ≫ forgetOpen ℝ ≫ toListBord =
      DimensionOne.baseToList ≫ renameLists elbowNames := by
  have hmap : ∀ {m k : ℕ} (y : ((openFieldBord (colouredFrameType ℝ)).obj
      (DimensionOne.Index.mk m k)) _⦋0⦌) (G : Family m k),
      ((forgetOpen ℝ ≫ toListBord).app _).app (op ⦋0⦌) y = familyVertex (G.rename elbowNames) →
      elementMap y ≫ forgetOpen ℝ ≫ toListBord =
        DimensionOne.corepAt (familyVertex G) ≫ renameLists elbowNames := fun y G e ↦ by
    refine (Local.elementMap_comp _ _).trans ((congrArg elementMap e).trans ?_)
    refine Eq.trans ?_ (Local.elementMap_comp (familyVertex G) (renameLists elbowNames)).symm
    exact congrArg elementMap (ComposableArrows.ext₀ rfl)
  have e₁ : pushout.inr _ _ ≫ lineOpenPairing =
      coprod.desc (elementMap openEndsVertex) (elementMap openUnitVertex) :=
    pushout.inr_desc _ _ _
  have e₂ : pushout.inr _ _ ≫ DimensionOne.baseToList =
      coprod.desc (DimensionOne.corepAt (familyVertex pointPair))
        (DimensionOne.corepAt (familyVertex noPoint)) :=
    pushout.inr_desc _ _ _
  refine pushout.hom_ext
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (pushout.inl_desc _ _ _)).trans
      ((hmap openArrowVertex (capFamily posName_ne_negName) ?_).trans
        ((congrArg (· ≫ _) DimensionOne.arrow_baseToList.symm).trans (Category.assoc _ _ _)))))
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) e₁).trans (Eq.trans ?_
      ((congrArg (· ≫ _) e₂.symm).trans (Category.assoc _ _ _)))))
  · refine toListBord_forgetOpen openArrowVertex fun φ hφ s ↦
      (crossingFamily_lineElbow φ (fun p ↦ congrFun (hφ p) 0) s).trans ?_
    exact Family.ext (funext fun β ↦ by
      obtain rfl : β = 0 := Subsingleton.elim _ _
      ext l
      simp [Family.mem_lists_rename, capFamily, elbowNames_apply, eq_comm])
  refine coprod.hom_ext ((coprod.inl_desc_assoc _ _ _).trans
      ((hmap openEndsVertex pointPair ?_).trans (coprod.inl_desc_assoc _ _ _).symm))
    ((coprod.inr_desc_assoc _ _ _).trans
      ((hmap openUnitVertex noPoint ?_).trans (coprod.inr_desc_assoc _ _ _).symm))
  · refine toListBord_forgetOpen openEndsVertex fun φ hφ s ↦
      (crossingFamily_lineEnds φ (fun p ↦ congrFun (hφ p) 0) s).trans ?_
    exact Family.ext (funext fun β ↦ by
      ext l
      fin_cases β <;> simp [Family.mem_lists_rename, capPoints, elbowNames_apply, eq_comm])
  · exact toListBord_forgetOpen openUnitVertex fun φ hφ s ↦
      Family.ext (funext fun β ↦ β.elim0)

/-! ### The pairing is good -/

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 1}

/-- **Theories of open framed curves restrict along the elbow to good pairings.** -/
theorem isGoodPairing_precomp_lineOpenPairing (hC : IsSymmetricMonoidalComplete C)
    (Z : (coherentNat openBord (Functor.uncurry.obj C)) _⦋0⦌) :
    DimensionOne.IsGoodPairing hC ((coherentNat.precomp (lineOpenPairing ≫ forgetOpen ℝ)
      (Functor.uncurry.obj C)).app (op ⦋0⦌) Z) := by
  have hw := HigherCat.Bridge.isWeakEquivalence_precomp (α := toListBord)
    (G := Functor.uncurry.obj C) DimensionOne.isWeakEquivalence_toListBord_app
    (Local.isTarget_of_isSymmetricMonoidalComplete hC).kan
  obtain ⟨c, hc⟩ := hw.bijective_mapπ₀.2
    (SSet.π₀.mk Z)
  obtain ⟨W, rfl⟩ := SSet.π₀.mk_surjective c
  rw [SSet.mapπ₀_mk] at hc
  have h := congrArg (SSet.mapπ₀ (coherentNat.precomp (lineOpenPairing ≫ forgetOpen ℝ)
    (Functor.uncurry.obj C))) hc.symm
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at h
  refine (DimensionOne.isGoodPairing_iff_of_π₀_eq hC h).2 ?_
  have e : ∀ {F F' F'' : DimensionOne.Diagram} (α : F'' ⟶ F') (β : F' ⟶ F)
      (V : (coherentNat F (Functor.uncurry.obj C)) _⦋0⦌),
      (coherentNat.precomp α _).app (op ⦋0⦌) ((coherentNat.precomp β _).app (op ⦋0⦌) V) =
        (coherentNat.precomp (α ≫ β) _).app (op ⦋0⦌) V := fun α β V ↦
    (ConcreteCategory.congr_hom (NatTrans.congr_app
      (coherentNat.precomp_comp α β (Functor.uncurry.obj C)) (op ⦋0⦌)) V).symm
  rw [e, Category.assoc, lineOpenPairing_toListBord, ← e]
  exact DimensionOne.isGoodPairing_precomp_baseToList hC _

/-- **Theories of coloured curves send the upper elbow to good pairings**, whatever the colours
along it. -/
theorem isGoodPairing_precomp_linePairing (hC : IsSymmetricMonoidalComplete C) {Y : Type}
    [TopologicalSpace Y] (f : C(ℝ, Y))
    (Z : (coherentNat (Opens.fieldBord (colouredFrameType Y)) (Functor.uncurry.obj C)) _⦋0⦌) :
    DimensionOne.IsGoodPairing hC ((coherentNat.precomp (linePairing ≫ recolour f)
      (Functor.uncurry.obj C)).app (op ⦋0⦌) Z) := by
  have h : Canon.IsHomotopic (coherentNat.precomp (linePairing ≫ recolour f)
      (Functor.uncurry.obj C))
      (coherentNat.precomp (linePairing ≫ recolour (ContinuousMap.const ℝ (f 0)))
        (Functor.uncurry.obj C)) := by
    rw [HigherCat.Bridge.precomp_eq, HigherCat.Bridge.precomp_eq]
    exact ((isHomotopic_precomp_linePairing f _).postcomp _).precomp _
  refine (DimensionOne.isGoodPairing_iff_of_π₀_eq hC (h.π₀_mk_eq Z)).2 ?_
  have e : linePairing ≫ recolour (ContinuousMap.const ℝ (f 0)) =
      (lineOpenPairing ≫ forgetOpen ℝ) ≫ plainColour (f 0) := by
    rw [← lineOpenPairing_openFieldι, Category.assoc, Category.assoc, forgetOpen_plainColour]
  rw [e, coherentNat.precomp_comp]
  exact isGoodPairing_precomp_lineOpenPairing hC _

/-- **Theories of coloured curves send the upper elbow with the colours of the cap to good
pairings.** -/
theorem isGoodPairing_capUpperPairing (hC : IsSymmetricMonoidalComplete C)
    (Z : (coherentNat (Opens.fieldBord (colouredFrameType upperDirections))
      (Functor.uncurry.obj C)) _⦋0⦌) :
    DimensionOne.IsGoodPairing hC ((coherentNat.precomp capUpperPairing
      (Functor.uncurry.obj C)).app (op ⦋0⦌) Z) :=
  isGoodPairing_precomp_linePairing hC upperColour Z

end CobordismLow.Slices
