import Canon.HigherFusion.GappedBoundary.Proofs.WalkingAdjunction.UniversalTarget

/-!
# Factorisation through a universal arrow

For an adjunction between complete Segal spaces every arrow out of the image of the left adjoint
factors, uniquely up to contractible choice, through a universal arrow with the same target.

## Main definitions

* `HigherFusion.SegalAdjunction.triangleArrows`: the triangles with first side in the
  image.
* `HigherFusion.SegalAdjunction.arrowPair`: their two arrows out of the image.

## Main results

* `HigherFusion.SegalAdjunction.rlp_arrowPair`
-/

open Canon Canon.SimplicialSpace
open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite Limits HomotopicalAlgebra
open CartesianMonoidalCategory (fst snd lift)
open SSet.modelCategoryQuillen

namespace HigherFusion.SegalAdjunction

variable {C₀ C₁ : SimplicialSpace.{0}} (A : SegalAdjunction C₀ C₁)

/-- The triangles whose first side is the image of an edge. -/
noncomputable abbrev triangleArrows : SSet.{0} :=
  pullback (A.left.app (op ⦋1⦌)) (C₁.face₂ 2)

/-- The long side of such a triangle. -/
noncomputable def longArrow : A.triangleArrows ⟶ A.arrows :=
  pullback.lift (pullback.fst _ _ ≫ C₀.face₁ 1) (pullback.snd _ _ ≫ C₁.face₂ 1) (by
    rw [Category.assoc, face₁_naturality, pullback.condition_assoc, δ_two_δ_one, Category.assoc])

/-- The second side of such a triangle. -/
noncomputable def lastArrow : A.triangleArrows ⟶ A.arrows :=
  pullback.lift (pullback.fst _ _ ≫ C₀.face₁ 0) (pullback.snd _ _ ≫ C₁.face₂ 0) (by
    rw [Category.assoc, face₁_naturality, pullback.condition_assoc, δ_two_δ_zero, Category.assoc])

@[reassoc]
theorem longArrow_fst : A.longArrow ≫ pullback.fst _ _ = pullback.fst _ _ ≫ C₀.face₁ 1 :=
  pullback.lift_fst _ _ _

@[reassoc]
theorem longArrow_snd : A.longArrow ≫ pullback.snd _ _ = pullback.snd _ _ ≫ C₁.face₂ 1 :=
  pullback.lift_snd _ _ _

@[reassoc]
theorem lastArrow_fst : A.lastArrow ≫ pullback.fst _ _ = pullback.fst _ _ ≫ C₀.face₁ 0 :=
  pullback.lift_fst _ _ _

@[reassoc]
theorem lastArrow_snd : A.lastArrow ≫ pullback.snd _ _ = pullback.snd _ _ ≫ C₁.face₂ 0 :=
  pullback.lift_snd _ _ _

/-- The long and second sides of the triangles, two arrows with one target. -/
noncomputable def arrowPair : A.triangleArrows ⟶ pullback A.arrowTarget A.arrowTarget :=
  pullback.lift A.longArrow A.lastArrow (by
    rw [longArrow_snd_assoc, lastArrow_snd_assoc, δ_one_δ_zero])

@[reassoc]
theorem arrowPair_fst : A.arrowPair ≫ pullback.fst _ _ = A.longArrow :=
  pullback.lift_fst _ _ _

@[reassoc]
theorem arrowPair_snd : A.arrowPair ≫ pullback.snd _ _ = A.lastArrow :=
  pullback.lift_snd _ _ _

/-- The pairs of an arrow and a universal one among all pairs. -/
noncomputable def universalPairs :
    pullback A.arrowTarget A.universalTarget ⟶ pullback A.arrowTarget A.arrowTarget :=
  pullback.map _ _ _ _ (𝟙 _) A.universalArrows.ι (𝟙 _) (by simp) (by simp)

@[reassoc]
theorem universalPairs_fst : A.universalPairs ≫ pullback.fst _ _ = pullback.fst _ _ :=
  (pullback.lift_fst _ _ _).trans (Category.comp_id _)

@[reassoc]
theorem universalPairs_snd :
    A.universalPairs ≫ pullback.snd _ _ = pullback.snd _ _ ≫ A.universalArrows.ι :=
  pullback.lift_snd _ _ _

variable (h₀ : C₀.IsCompleteSegalSpace) (h₁ : C₁.IsCompleteSegalSpace)
  (hF₀ : C₀.IsDiscretelyFibrant) (hF₁ : C₁.IsDiscretelyFibrant)

include h₀ h₁ hF₀ hF₁

/-- Factorisations with one pair of arrows are homotopic. -/
theorem isHomotopic_of_arrowPair_eq {K : SSet.{0}}
    {c c' : K ⟶ pullback A.arrowPair A.universalPairs}
    (h : c ≫ pullback.snd _ _ = c' ≫ pullback.snd _ _) : IsHomotopic c c' := by
  let H₀ := IsSegalSpace.cotensor h₀.toIsSegalSpace hF₀ K
  let H₁ := IsSegalSpace.cotensor h₁.toIsSegalSpace hF₁ K
  let S := A.cotensor h₀ h₁ K
  let w := c ≫ pullback.snd A.arrowPair A.universalPairs
  let v := w ≫ pullback.snd A.arrowTarget A.universalTarget
  let y := w ≫ pullback.fst A.arrowTarget A.universalTarget ≫ pullback.fst _ _
  let e := w ≫ pullback.fst A.arrowTarget A.universalTarget ≫ pullback.snd _ _
  let y' := v ≫ A.universalArrows.ι ≫ pullback.fst _ _
  let e' := v ≫ A.universalArrows.ι ≫ pullback.snd _ _
  let z := v ≫ A.universalTarget
  have sides : ∀ d : K ⟶ pullback A.arrowPair A.universalPairs, d ≫ pullback.snd _ _ = w →
      (d ≫ pullback.fst _ _ ≫ pullback.fst _ _) ≫ C₀.face₁ 1 = y ∧
      (d ≫ pullback.fst _ _ ≫ pullback.snd _ _) ≫ C₁.face₂ 1 = e ∧
      (d ≫ pullback.fst _ _ ≫ pullback.fst _ _) ≫ C₀.face₁ 0 = y' ∧
      (d ≫ pullback.fst _ _ ≫ pullback.snd _ _) ≫ C₁.face₂ 0 = e' := by
    intro d hd
    simp only [y, e, y', e', v, Category.assoc, ← hd, ← A.universalPairs_fst_assoc,
      ← A.universalPairs_snd_assoc, ← pullback.condition_assoc, A.arrowPair_fst_assoc,
      A.arrowPair_snd_assoc, A.longArrow_fst, A.longArrow_snd, A.lastArrow_fst,
      A.lastArrow_snd, and_self]
  let β := c ≫ pullback.fst A.arrowPair A.universalPairs ≫ pullback.fst _ _
  let β' := c' ≫ pullback.fst A.arrowPair A.universalPairs ≫ pullback.fst _ _
  let τ := c ≫ pullback.fst A.arrowPair A.universalPairs ≫ pullback.snd _ _
  let τ' := c' ≫ pullback.fst A.arrowPair A.universalPairs ≫ pullback.snd _ _
  obtain ⟨hβ₁, hτ₁, hβ₀, hτ₀⟩ := sides c rfl
  obtain ⟨hβ₁', hτ₁', hβ₀', hτ₀'⟩ := sides c' h.symm
  have hye : y ≫ A.left.app (op ⦋0⦌) = e ≫ C₁.face₁ 1 := by
    simp only [y, e, Category.assoc, pullback.condition]
  have hye' : y' ≫ A.left.app (op ⦋0⦌) = e' ≫ C₁.face₁ 1 := by
    simp only [y', e', Category.assoc, pullback.condition]
  have he₀ : (vertexMap (C₁ ⋙ ihom K) ⦋1⦌ 0).app _ (ihomVertex e') =
      ((Functor.whiskerRight A.left (ihom K)).app (op ⦋0⦌)).app _ (ihomVertex y') :=
    (vertexMap_ihomVertex C₁ e').1.trans ((congrArg ihomVertex hye'.symm).trans
      (ihom_map_ihomVertex _ _).symm)
  have he₁ : (vertexMap (C₁ ⋙ ihom K) ⦋1⦌ 1).app _ (ihomVertex e') = ihomVertex z :=
    (vertexMap_ihomVertex C₁ e').2.trans (congrArg ihomVertex (by
      simp only [e', z, universalTarget, arrowTarget, Category.assoc]))
  have hd₀ : (vertexMap (C₁ ⋙ ihom K) ⦋1⦌ 0).app _ (ihomVertex e) =
      ((Functor.whiskerRight A.left (ihom K)).app (op ⦋0⦌)).app _ (ihomVertex y) :=
    (vertexMap_ihomVertex C₁ e).1.trans ((congrArg ihomVertex hye.symm).trans
      (ihom_map_ihomVertex _ _).symm)
  have hd₁ : (vertexMap (C₁ ⋙ ihom K) ⦋1⦌ 1).app _ (ihomVertex e) = ihomVertex z :=
    (vertexMap_ihomVertex C₁ e).2.trans (congrArg ihomVertex (by
      simp only [e, z, v, w, Category.assoc]
      refine congrArg (fun f ↦ c ≫ pullback.snd _ _ ≫ f) ?_
      exact pullback.condition))
  let α' := HomotopyCategory.homOf H₁ (ihomVertex e') he₀ he₁
  have hα' : IsIso (S.unitHom H₀ H₁ ⟨ihomVertex y'⟩ ≫ (S.rightFunctor H₀ H₁).map α') :=
    A.isIso_transpose_of_universalArrows h₀ h₁ hF₀ hF₁ v y' z e' rfl rfl
      (he₀.trans (ihom_map_ihomVertex _ _)) he₁
  have ends : ∀ b : K ⟶ C₀ _⦋1⦌, b ≫ C₀.face₁ 1 = y → b ≫ C₀.face₁ 0 = y' →
      (vertexMap (C₀ ⋙ ihom K) ⦋1⦌ 0).app _ (ihomVertex b) = ihomVertex y ∧
        (vertexMap (C₀ ⋙ ihom K) ⦋1⦌ 1).app _ (ihomVertex b) = ihomVertex y' := fun b hy hy' ↦
    ⟨(vertexMap_ihomVertex C₀ b).1.trans (congrArg ihomVertex hy),
      (vertexMap_ihomVertex C₀ b).2.trans (congrArg ihomVertex hy')⟩
  have comp : ∀ (b : K ⟶ C₀ _⦋1⦌) (t : K ⟶ C₁ _⦋2⦌) (hy : b ≫ C₀.face₁ 1 = y)
      (hy' : b ≫ C₀.face₁ 0 = y'), b ≫ A.left.app (op ⦋1⦌) = t ≫ C₁.face₂ 2 →
      t ≫ C₁.face₂ 1 = e → t ≫ C₁.face₂ 0 = e' →
      (S.leftFunctor H₀ H₁).map (HomotopyCategory.homOf H₀ (ihomVertex b) (ends b hy hy').1
        (ends b hy hy').2) ≫ α' = HomotopyCategory.homOf H₁ (ihomVertex e) hd₀ hd₁ := by
    intro b t hy hy' h2 h1 h0
    erw [HomotopyCategory.map_map_homOf]
    refine HomotopyCategory.homOf_triangle H₁ (ihomVertex t) ?_ ?_ ?_ _ _ _ _ _ _
    · exact (ihom_map_ihomVertex _ _).trans ((congrArg ihomVertex h2.symm).trans
        (ihom_map_ihomVertex _ _).symm)
    · exact (ihom_map_ihomVertex _ _).trans (congrArg ihomVertex h0)
    · exact (ihom_map_ihomVertex _ _).trans (congrArg ihomVertex h1)
  have hc : β ≫ A.left.app (op ⦋1⦌) = τ ≫ C₁.face₂ 2 := by
    simp only [β, τ, Category.assoc, pullback.condition]
  have hc' : β' ≫ A.left.app (op ⦋1⦌) = τ' ≫ C₁.face₂ 2 := by
    simp only [β', τ', Category.assoc, pullback.condition]
  have hbb := (S.bijective_comp_of_isIso H₀ H₁ (IsDiscretelyFibrant.cotensor hF₀ K)
      (IsDiscretelyFibrant.cotensor hF₁ K)
    (x := ⟨ihomVertex y⟩) (y := ⟨ihomVertex y'⟩) α').1
      ((comp β τ hβ₁ hβ₀ hc hτ₁ hτ₀).trans (comp β' τ' hβ₁' hβ₀' hc' hτ₁' hτ₀').symm)
  obtain ⟨Hb, hb₀, hb₁, hbs, hbt⟩ :=
    exists_homotopy_of_homOf_eq h₀.toIsSegalSpace hF₀ (a := y) (b := y') rfl rfl hbb
  let P := pullback (C₀.face₁ 0) (A.universalArrows.ι ≫ pullback.fst _ _)
  let pairs : P ⟶ pullback (C₁.face₁ 0) (C₁.face₁ 1) :=
    pullback.lift (pullback.fst _ _ ≫ A.left.app (op ⦋1⦌))
      (pullback.snd _ _ ≫ A.universalArrows.ι ≫ pullback.snd _ _) (by
        rw [Category.assoc, ← face₁_naturality, pullback.condition_assoc]
        simp only [Category.assoc, pullback.condition])
  let tri := pullback.lift (C₁.face₂ 2) (C₁.face₂ 0) δ_two_δ_zero
  have hQ : (MorphismProperty.monomorphisms SSet.{0}).rlp (pullback.fst pairs tri) :=
    MorphismProperty.of_isPullback (P := (MorphismProperty.monomorphisms SSet.{0}).rlp)
      (IsPullback.of_hasPullback pairs tri).flip (hF₁.isStrictSegal h₁.toIsSegalSpace).triangle
  have cond₂ : pullback.fst pairs tri ≫ pullback.fst _ _ ≫ A.left.app (op ⦋1⦌) =
      pullback.snd pairs tri ≫ C₁.face₂ 2 := by
    simpa only [pairs, tri, Category.assoc, pullback.lift_fst] using
      pullback.condition (f := pairs) (g := tri) =≫ pullback.fst _ _
  have cond₀ : pullback.fst pairs tri ≫ pullback.snd _ _ ≫ A.universalArrows.ι ≫ pullback.snd _ _ =
      pullback.snd pairs tri ≫ C₁.face₂ 0 := by
    simpa only [pairs, tri, Category.assoc, pullback.lift_snd] using
      pullback.condition (f := pairs) (g := tri) =≫ pullback.snd _ _
  let r : pullback pairs tri ⟶ A.triangleArrows :=
    pullback.lift (pullback.fst _ _ ≫ pullback.fst _ _) (pullback.snd _ _)
      ((Category.assoc _ _ _).trans cond₂)
  let s : pullback pairs tri ⟶ (A.universalArrows : SSet.{0}) :=
    pullback.fst _ _ ≫ pullback.snd _ _
  have hrs : r ≫ A.lastArrow = s ≫ A.universalArrows.ι := by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, lastArrow_fst, pullback.lift_fst_assoc]
      simp only [s, Category.assoc]
      exact congrArg (pullback.fst _ _ ≫ ·) pullback.condition
    · rw [Category.assoc, lastArrow_snd, pullback.lift_snd_assoc]
      simp only [s, Category.assoc]
      exact cond₀.symm
  have hrt : (r ≫ A.longArrow) ≫ A.arrowTarget = s ≫ A.universalTarget := by
    rw [← reassoc_of% hrs, ← arrowPair_fst, ← arrowPair_snd]
    simp only [Category.assoc, pullback.condition]
  let m : pullback pairs tri ⟶ pullback A.arrowPair A.universalPairs :=
    pullback.lift r (pullback.lift (r ≫ A.longArrow) s hrt) (by
      refine pullback.hom_ext ?_ ?_
      · simp only [Category.assoc, arrowPair_fst, universalPairs_fst, pullback.lift_fst]
      · simp only [Category.assoc, arrowPair_snd, universalPairs_snd, pullback.lift_snd_assoc,
          hrs])
  have hP : ∀ b : K ⟶ C₀ _⦋1⦌, b ≫ C₀.face₁ 0 = y' →
      b ≫ C₀.face₁ 0 = v ≫ A.universalArrows.ι ≫ pullback.fst _ _ := fun _ h ↦ h
  have lifts : ∀ d : K ⟶ pullback A.arrowPair A.universalPairs, d ≫ pullback.snd _ _ = w →
      ∀ (b : K ⟶ C₀ _⦋1⦌) (t : K ⟶ C₁ _⦋2⦌), d ≫ pullback.fst _ _ ≫ pullback.fst _ _ = b →
        d ≫ pullback.fst _ _ ≫ pullback.snd _ _ = t → ∀ (hy' : b ≫ C₀.face₁ 0 = y'),
      ∃ q : K ⟶ pullback pairs tri, q ≫ pullback.fst _ _ = pullback.lift b v (hP b hy') ∧
        q ≫ m = d := by
    rintro d hd b t rfl rfl hy'
    have hd' : pullback.lift _ v (hP _ hy') ≫ pairs =
        (d ≫ pullback.fst _ _ ≫ pullback.snd _ _) ≫ tri := by
      refine pullback.hom_ext ?_ ?_
      · simp only [pairs, tri, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc,
          pullback.condition]
      · simp only [pairs, tri, Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc]
        have := (sides d hd).2.2.2
        simp only [e', Category.assoc] at this
        exact this.symm
    refine ⟨pullback.lift _ _ hd', pullback.lift_fst _ _ _, ?_⟩
    · have hr : pullback.lift _ _ hd' ≫ r = d ≫ pullback.fst _ _ := by
        refine pullback.hom_ext ?_ ?_ <;>
          simp only [r, Category.assoc, pullback.lift_fst, pullback.lift_snd,
            pullback.lift_fst_assoc]
      refine pullback.hom_ext ?_ (pullback.hom_ext ?_ ?_)
      · simp only [m, Category.assoc, pullback.lift_fst, hr]
      · simp only [m, Category.assoc, pullback.lift_snd_assoc, pullback.lift_fst]
        rw [reassoc_of% hr, ← arrowPair_fst, pullback.condition_assoc, universalPairs_fst]
      · simp only [m, s, Category.assoc, pullback.lift_snd, pullback.lift_fst_assoc]
        simp only [v, ← hd, Category.assoc]
  obtain ⟨q, hq, hqm⟩ := lifts c rfl β τ rfl rfl hβ₀
  obtain ⟨q', hq', hqm'⟩ := lifts c' h.symm β' τ' rfl rfl hβ₀'
  have hH : Hb ≫ C₀.face₁ 0 = (fst K Δ[1] ≫ v) ≫ A.universalArrows.ι ≫ pullback.fst _ _ :=
    hbt.trans (Category.assoc _ _ _).symm
  have hh : IsHomotopic (pullback.lift β v (hP β hβ₀) : K ⟶ P)
      (pullback.lift β' v (hP β' hβ₀')) := by
    refine .of_homotopy (pullback.lift Hb (fst _ _ ≫ v) hH) ?_ ?_ <;> refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, hb₀]
    · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, ← Category.assoc]
      simp
    · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, hb₁]
    · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, ← Category.assoc]
      simp
  have hh' : IsHomotopic (q ≫ pullback.fst pairs tri) (q' ≫ pullback.fst pairs tri) :=
    ((IsHomotopic.of_eq hq).trans hh).trans (.of_eq hq'.symm)
  exact hqm ▸ hqm' ▸ (IsHomotopic.of_rlp hQ hh').postcomp m

/-- Every pair of an arrow and a universal one is, up to homotopy, that of a factorisation. -/
theorem exists_arrowPair_isHomotopic {K : SSet.{0}}
    (w : K ⟶ pullback A.arrowTarget A.universalTarget) :
    ∃ c : K ⟶ pullback A.arrowPair A.universalPairs, IsHomotopic (c ≫ pullback.snd _ _) w := by
  let H₀ := IsSegalSpace.cotensor h₀.toIsSegalSpace hF₀ K
  let H₁ := IsSegalSpace.cotensor h₁.toIsSegalSpace hF₁ K
  let S := A.cotensor h₀ h₁ K
  let v := w ≫ pullback.snd A.arrowTarget A.universalTarget
  let y := w ≫ pullback.fst A.arrowTarget A.universalTarget ≫ pullback.fst _ _
  let e := w ≫ pullback.fst A.arrowTarget A.universalTarget ≫ pullback.snd _ _
  let y' := v ≫ A.universalArrows.ι ≫ pullback.fst _ _
  let e' := v ≫ A.universalArrows.ι ≫ pullback.snd _ _
  let z := v ≫ A.universalTarget
  have hye : y ≫ A.left.app (op ⦋0⦌) = e ≫ C₁.face₁ 1 := by
    simp only [y, e, Category.assoc, pullback.condition]
  have hye' : y' ≫ A.left.app (op ⦋0⦌) = e' ≫ C₁.face₁ 1 := by
    simp only [y', e', Category.assoc, pullback.condition]
  have he₀ : (vertexMap (C₁ ⋙ ihom K) ⦋1⦌ 0).app _ (ihomVertex e') =
      ((Functor.whiskerRight A.left (ihom K)).app (op ⦋0⦌)).app _ (ihomVertex y') :=
    (vertexMap_ihomVertex C₁ e').1.trans ((congrArg ihomVertex hye'.symm).trans
      (ihom_map_ihomVertex _ _).symm)
  have he₁ : (vertexMap (C₁ ⋙ ihom K) ⦋1⦌ 1).app _ (ihomVertex e') = ihomVertex z :=
    (vertexMap_ihomVertex C₁ e').2.trans (congrArg ihomVertex (by
      simp only [e', z, universalTarget, arrowTarget, Category.assoc]))
  have hd₀ : (vertexMap (C₁ ⋙ ihom K) ⦋1⦌ 0).app _ (ihomVertex e) =
      ((Functor.whiskerRight A.left (ihom K)).app (op ⦋0⦌)).app _ (ihomVertex y) :=
    (vertexMap_ihomVertex C₁ e).1.trans ((congrArg ihomVertex hye.symm).trans
      (ihom_map_ihomVertex _ _).symm)
  have hd₁ : (vertexMap (C₁ ⋙ ihom K) ⦋1⦌ 1).app _ (ihomVertex e) = ihomVertex z :=
    (vertexMap_ihomVertex C₁ e).2.trans (congrArg ihomVertex (by
      simp only [e, z, v, Category.assoc]
      exact congrArg (w ≫ ·) pullback.condition))
  let α' := HomotopyCategory.homOf H₁ (ihomVertex e') he₀ he₁
  have hα' : IsIso (S.unitHom H₀ H₁ ⟨ihomVertex y'⟩ ≫ (S.rightFunctor H₀ H₁).map α') :=
    A.isIso_transpose_of_universalArrows h₀ h₁ hF₀ hF₁ v y' z e' rfl rfl
      (he₀.trans (ihom_map_ihomVertex _ _)) he₁
  obtain ⟨b, hb⟩ := (S.bijective_comp_of_isIso H₀ H₁ (IsDiscretelyFibrant.cotensor hF₀ K)
      (IsDiscretelyFibrant.cotensor hF₁ K)
    (x := ⟨ihomVertex y⟩) (y := ⟨ihomVertex y'⟩) α').2
      (HomotopyCategory.homOf H₁ (ihomVertex e) hd₀ hd₁)
  dsimp only at hb
  obtain ⟨x, hx₀, hx₁, rfl⟩ := HomotopyCategory.exists_homOf H₀ (IsDiscretelyFibrant.cotensor hF₀
      K) b
  obtain ⟨β, rfl⟩ := ihomVertex_surjective x
  have hβ₁ : β ≫ C₀.face₁ 1 = y :=
    ihomVertex_injective ((vertexMap_ihomVertex C₀ β).1.symm.trans hx₀)
  have hβ₀ : β ≫ C₀.face₁ 0 = y' :=
    ihomVertex_injective ((vertexMap_ihomVertex C₀ β).2.symm.trans hx₁)
  have hT : (β ≫ A.left.app (op ⦋1⦌)) ≫ C₁.face₁ 0 = e' ≫ C₁.face₁ 1 := by
    rw [Category.assoc, ← face₁_naturality, reassoc_of% hβ₀, hye']
  obtain ⟨τ, hτ⟩ := exists_comp_eq_of_rlp (hF₁.isStrictSegal h₁.toIsSegalSpace).triangle
    (pullback.lift _ _ hT)
  have hτ₂ : τ ≫ C₁.face₂ 2 = β ≫ A.left.app (op ⦋1⦌) := by
    simpa only [Category.assoc, pullback.lift_fst] using hτ =≫ pullback.fst _ _
  have hτ₀ : τ ≫ C₁.face₂ 0 = e' := by
    simpa only [Category.assoc, pullback.lift_snd] using hτ =≫ pullback.snd _ _
  let p : K ⟶ A.triangleArrows := pullback.lift β τ hτ₂.symm
  have hlast : p ≫ A.lastArrow = v ≫ A.universalArrows.ι := by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, lastArrow_fst, pullback.lift_fst_assoc, hβ₀]
      simp only [y', Category.assoc]
    · rw [Category.assoc, lastArrow_snd, pullback.lift_snd_assoc, hτ₀]
      simp only [e', Category.assoc]
  have hsrc : y ≫ A.left.app (op ⦋0⦌) = (τ ≫ C₁.face₂ 1) ≫ C₁.face₁ 1 := by
    rw [Category.assoc τ, ← δ_two_δ_one, reassoc_of% hτ₂, ← face₁_naturality, reassoc_of% hβ₁]
  have htgt : (τ ≫ C₁.face₂ 1) ≫ C₁.face₁ 0 = e' ≫ C₁.face₁ 0 := by
    rw [Category.assoc τ, δ_one_δ_zero, reassoc_of% hτ₀]
  suffices h' : ∃ u₀ u₁, HomotopyCategory.homOf H₁ (ihomVertex (τ ≫ C₁.face₂ 1))
      (x := ((Functor.whiskerRight A.left (ihom K)).app (op ⦋0⦌)).app _ (ihomVertex y))
      (y := ihomVertex z) u₀ u₁ = HomotopyCategory.homOf H₁ (ihomVertex e) hd₀ hd₁ by
    obtain ⟨_, _, h'⟩ := h'
    obtain ⟨H, hH₀, hH₁, hHt⟩ :=
      A.exists_homotopy_arrows_of_homOf_eq hF₁ h₁.toIsSegalSpace hsrc hye h'
    have hplong : p ≫ A.longArrow = pullback.lift y _ hsrc := by
      refine pullback.hom_ext ?_ ?_
      · rw [Category.assoc, longArrow_fst, pullback.lift_fst_assoc, hβ₁, pullback.lift_fst]
      · rw [Category.assoc, longArrow_snd, pullback.lift_snd_assoc, pullback.lift_snd]
    have hlift : (p ≫ A.longArrow) ≫ A.arrowTarget = v ≫ A.universalTarget := by
      rw [← reassoc_of% hlast, ← arrowPair_fst, ← arrowPair_snd]
      simp only [Category.assoc, pullback.condition]
    refine ⟨pullback.lift p (pullback.lift _ v hlift) (pullback.hom_ext ?_ ?_), ?_⟩
    · simp only [Category.assoc, arrowPair_fst, universalPairs_fst, pullback.lift_fst]
    · simp only [Category.assoc, arrowPair_snd, universalPairs_snd, pullback.lift_snd_assoc, hlast]
    have hHv : H ≫ A.arrowTarget = (fst _ _ ≫ v) ≫ A.universalTarget :=
      hHt.trans (Category.assoc _ _ _).symm
    rw [pullback.lift_snd]
    refine .of_homotopy (pullback.lift H (fst _ _ ≫ v) hHv) ?_ ?_ <;> refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, hH₀, hplong]
    · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, ← Category.assoc]
      simp
    · rw [Category.assoc, pullback.lift_fst, hH₁]
      refine pullback.hom_ext ?_ ?_ <;>
        simp only [y, e, Category.assoc, pullback.lift_fst, pullback.lift_snd]
    · rw [Category.assoc, pullback.lift_snd, ← Category.assoc]
      simp [v]
  refine ⟨?_, ?_, ?_⟩
  · exact (vertexMap_ihomVertex C₁ _).1.trans ((congrArg ihomVertex hsrc.symm).trans
      (ihom_map_ihomVertex _ _).symm)
  · exact (vertexMap_ihomVertex C₁ _).2.trans ((congrArg ihomVertex htgt).trans
      ((vertexMap_ihomVertex C₁ e').2.symm.trans he₁))
  · refine Eq.trans ?_ hb
    erw [HomotopyCategory.map_map_homOf]
    refine (HomotopyCategory.homOf_triangle H₁ (ihomVertex τ) ?_ ?_ ?_ _ _ _ _ _ _).symm
    · exact (ihom_map_ihomVertex _ _).trans ((congrArg ihomVertex hτ₂).trans
        (ihom_map_ihomVertex _ _).symm)
    · exact (ihom_map_ihomVertex _ _).trans (congrArg ihomVertex hτ₀)
    · exact ihom_map_ihomVertex _ _

/-- Factorisations through universal arrows are unique up to contractible choice, once the pair
of arrows of a triangle is a fibration. -/
theorem rlp_arrowPair [Fibration A.arrowPair] :
    (MorphismProperty.monomorphisms SSet.{0}).rlp (pullback.snd A.arrowPair A.universalPairs) := by
  have := h₁.isKan (op ⦋0⦌)
  have := A.fibration_arrowTarget h₀ hF₁
  have : Fibration A.universalArrows.ι := fibration_componentsSubcomplex_ι _ _
  have : Fibration A.universalTarget := inferInstance
  have : SSet.KanComplex (A.universalArrows : SSet.{0}) := isFibrant_of_fibration A.universalTarget
  have : Fibration (pullback.snd A.arrowTarget A.universalTarget) :=
    (SSet.modelCategoryQuillen.fibration_iff _).2 (MorphismProperty.pullback_snd _ _
      ((SSet.modelCategoryQuillen.fibration_iff _).1 inferInstance))
  have : SSet.KanComplex (pullback A.arrowTarget A.universalTarget) :=
    isFibrant_of_fibration (pullback.snd A.arrowTarget A.universalTarget)
  have : Fibration (pullback.snd A.arrowPair A.universalPairs) :=
    (SSet.modelCategoryQuillen.fibration_iff _).2 (MorphismProperty.pullback_snd _ _
      ((SSet.modelCategoryQuillen.fibration_iff _).1 inferInstance))
  have : SSet.KanComplex (pullback A.arrowPair A.universalPairs) :=
    isFibrant_of_fibration (pullback.snd A.arrowPair A.universalPairs)
  refine (IsWeakEquivalence.of_bijective_ihom_map fun K ↦ ⟨fun c c' h ↦ ?_, fun c ↦ ?_⟩
    ).rlp_of_fibration
  · induction c using π₀_ihom_induction with
    | h v =>
      induction c' using π₀_ihom_induction with
      | h v' =>
        rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, ihom_map_ihomVertex, ihom_map_ihomVertex] at h
        obtain ⟨v'', hv'', hh⟩ :=
          IsHomotopic.exists_lift (pullback.snd A.arrowPair A.universalPairs) v h
        exact hh.trans (A.isHomotopic_of_arrowPair_eq h₀ h₁ hF₀ hF₁ hv'')
  · induction c using π₀_ihom_induction with
    | h w =>
      obtain ⟨v, hv⟩ := A.exists_arrowPair_isHomotopic h₀ h₁ hF₀ hF₁ w
      exact ⟨SSet.π₀.mk (ihomVertex v), by
        rw [SSet.mapπ₀_mk, ihom_map_ihomVertex]
        exact hv⟩

end HigherFusion.SegalAdjunction
