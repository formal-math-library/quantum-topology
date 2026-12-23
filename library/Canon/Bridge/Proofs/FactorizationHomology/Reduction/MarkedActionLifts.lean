/-
First-marked lifts of the simplices of the action on the marked plane.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedLifts

/-!
# Lifts of the simplices of the action

The isotopies of associativity and of the unit at the attachment, the loop round the centre and
the full turn keep the first origin fixed, so they have first-marked lifts; a lift of a homotopy
is the triangle of one path over it and an identity, and a triangle of covering morphisms of
first-marked families is a lift of the triangle of the morphisms under them.

* `exists_attachAssoc_lift`, `exists_attachUnit_lift`, `exists_centreLoop_lift`,
  `exists_centreTurn_lift`: the lifts.
* `exists_partHomotopy_of_lift`, `isFirstMarkedLift_partTriangle`: their forms.
-/

universe u w

open CategoryTheory Simplicial Opposite InfinityCat InfinityCat.OperadicNerve
open scoped unitInterval

noncomputable section

namespace FactorizationHomology.Bridge

open MarkedPointSurface Mkd2Op Mfld2Op IncreasingMap

/-- The centre of the plane. -/
abbrev planeCentre : Surface.plane.{u} false := ModelDisk.ofPlane 0

theorem not_isBoundaryPoint_planeCentre :
    ¬ (Surface.plane.{u} false).corners.IsBoundaryPoint planeCentre :=
  ModelDisk.not_isBoundaryPoint_orthant_empty _

/-- The centre of one plane. -/
def centresOne : Points (Mfld2Op.single (Surface.plane.{u} false)) :=
  ⟨fun _ => planeCentre, fun _ => not_isBoundaryPoint_planeCentre⟩

/-- The centres of a plane and a disc. -/
def centresTwo : Points (withDisk (Surface.plane.{u} false)) :=
  ⟨fun i => match i with
    | 0 => planeCentre
    | 1 => planeCentre,
    fun i => by fin_cases i <;> exact not_isBoundaryPoint_planeCentre⟩

/-- The centres of a plane and two discs. -/
def centresThree : Points (withTwoDisks (Surface.plane.{u} false)) :=
  ⟨fun i => match i with
    | 0 => planeCentre
    | 1 => planeCentre
    | 2 => planeCentre,
    fun i => by fin_cases i <;> exact not_isBoundaryPoint_planeCentre⟩

theorem isFirstMarked_centresOne : IsFirstMarked (markFam centresOne.{u}) := fun i => by
  fin_cases i; rfl

theorem isFirstMarked_centresTwo : IsFirstMarked (markFam centresTwo.{u}) := fun i => by
  fin_cases i <;> rfl

theorem isFirstMarked_centresThree : IsFirstMarked (markFam centresThree.{u}) := fun i => by
  fin_cases i <;> rfl

theorem push_planeCentre {β : IncreasingMap} (hβ : β.FixesNonpos) :
    (Surface.forget false).map (Surface.push (𝟙 (Surface.plane.{u} false))
      Surface.isProperAtEnd_id β hβ) planeCentre = planeCentre := by
  rw [Surface.push_id_collar β hβ]
  exact toContinuousMap_planeProd_zero (hβ 0 le_rfl) rfl

/-- The isotopy of associativity at the attachment has a lift. -/
theorem exists_attachAssoc_lift : ∃ x, IsFirstMarkedLift x (OperadicNerve.homotopy
    (attachAssocPath (𝟙 (Surface.plane.{u} false)) Surface.isProperAtEnd_id)) :=
  exists_isFirstMarkedLift_homotopy (by decide) (by decide) isFirstMarked_centresThree
    isFirstMarked_centresOne _ fun t i hi => by
      obtain rfl : i = 0 := Fin.ext hi
      exact ⟨0, _, rfl, rfl, push_planeCentre
        (fixesNonpos_squeeze.mix (fixesNonpos_squeeze.comp fixesNonpos_squeeze) t)⟩

/-- The isotopy of the unit at the attachment has a lift. -/
theorem exists_attachUnit_lift : ∃ x, IsFirstMarkedLift x (OperadicNerve.homotopy
    (attachUnitPath (𝟙 (Surface.plane.{u} false)) Surface.isProperAtEnd_id)) :=
  exists_isFirstMarkedLift_homotopy (by decide) (by decide) isFirstMarked_centresOne
    isFirstMarked_centresOne _ fun t i hi => by
      obtain rfl : i = 0 := Fin.ext hi
      exact ⟨0, _, rfl, rfl, push_planeCentre (fixesNonpos_id.mix fixesNonpos_squeeze t)⟩

/-- The loop round the centre has a lift. -/
theorem exists_centreLoop_lift : ∃ γ : Path (attachHom (𝟙 (Surface.plane.{u} false))
      Surface.isProperAtEnd_id) (attachHom _ Surface.isProperAtEnd_id),
    (∀ t, γ t = centreLoop t) ∧ ∃ x, IsFirstMarkedLift x (OperadicNerve.homotopy γ) :=
  ⟨{ toFun := fun t : I => centreLoop t
     continuous_toFun := continuous_centreLoop
     source' := centreLoop_zero
     target' := centreLoop_one }, fun _ => rfl,
    exists_isFirstMarkedLift_homotopy (by decide) (by decide) isFirstMarked_centresTwo
      isFirstMarked_centresOne _ fun t i hi => by
        obtain rfl : i = 0 := Fin.ext hi
        refine ⟨0, _, rfl, rfl, toContinuousMap_planeProd_zero ?_ ?_⟩ <;>
          simp [mix_apply, fixesNonpos_squeeze 0 le_rfl, bounded_zero]⟩

/-- The full turn about the centre has a lift. -/
theorem exists_centreTurn_lift :
    ∃ γ : Path (𝟙 (Mfld2Op.single (Surface.plane.{u} false))) (𝟙 _),
      (∀ t, γ t = centreTurn (1 - t)) ∧
        ∃ x, IsFirstMarkedLift x (OperadicNerve.homotopy γ) := by
  have hC : Continuous fun t : I => centreTurn.{u} (1 - t) :=
    Fam.Hom.continuous_ofCopies (U := Surface.forget.{u} false) (fun _ => 0)
      (fun (t : I) (_ : Fin 1) => Surface.planeRot.{u} (2 * Real.pi * (1 - t)))
      (fun _ _ => Surface.injective_forget_false_map _)
      (fun _ i i' h => absurd (Subsingleton.elim i i') h) fun _ =>
      Surface.continuous_planeRot.comp
        (continuous_const.mul (continuous_const.sub continuous_subtype_val))
  have he : ∀ t : ℝ, Real.cos (2 * Real.pi * t) = 1 → Real.sin (2 * Real.pi * t) = 0 →
      centreTurn.{u} t = 𝟙 (Mfld2Op.single (Surface.plane.{u} false)) := fun t hc hs => by
    unfold centreTurn
    rw [Surface.planeRot_eq_id hc hs]
    exact Subtype.ext (funext fun i => by rw [Subsingleton.elim i 0]; rfl)
  refine ⟨⟨⟨_, hC⟩, he _ (by simp) (by simp), he _ (by simp) (by simp)⟩, fun _ => rfl,
    exists_isFirstMarkedLift_homotopy (by decide) (by decide) isFirstMarked_centresOne
      isFirstMarked_centresOne _ fun t i hi => ?_⟩
  obtain rfl : i = 0 := Subsingleton.elim _ _
  refine ⟨0, _, rfl, rfl, ?_⟩
  erw [Surface.forget_map_planeHom]
  exact congrArg ModelDisk.ofPlane (by
    ext j
    fin_cases j <;> simp [PlaneMap.rot, centresOne, planeCentre, ModelDisk.toPlane_ofPlane])

/-- A first-marked lift of a homotopy is the triangle of one isotopy over it and an identity. -/
theorem exists_partHomotopy_of_lift {A C : coveringClass.{w + 1}.Wide}
    (hA : IsFirstMarked A.fam) (hC : IsFirstMarked C.fam) {X Z : SurfaceFamilies.{w + 1}}
    (eA : forgetFam.obj A.fam = X) (eC : forgetFam.obj C.fam = Z) {e h : A ⟶ C} {e₀ h₀ : X ⟶ Z}
    (he : forgetFam.map e.1 ≍ e₀) (hh : forgetFam.map h.1 ≍ h₀) {γ₀ : Path e₀ h₀}
    {x : (Mkd2Op.{w + 1}).1 _⦋2⦌} (hx : IsFirstMarkedLift x (OperadicNerve.homotopy γ₀)) :
    ∃ γ : Path e h, (∀ t, forgetFam.map (γ t).1 ≍ γ₀ t) ∧
      x = (partTriangle (P := coveringPart.{w}) (X := ⟨A, trivial⟩) (Y := ⟨C, trivial⟩)
        (Z := ⟨C, trivial⟩) h (𝟙 C) (γ.cast rfl (Category.comp_id h))).simplex := by
  obtain ⟨e₁, γ, hγ, hxe⟩ :=
    exists_partTriangle_of_lift hA hC hC eA eC eC hh (heq_forgetFam_id eC) hx
  obtain rfl : e = e₁ := by
    refine FamClass.wide_ext (injective_famFunctor_map _ _ (eq_of_heq (he.trans ?_)))
    have h' := hγ 0
    simp only [Path.source] at h'
    exact h'.symm
  exact ⟨γ.cast rfl (Category.comp_id h).symm, hγ, hxe⟩

/-- A triangle of covering morphisms of first-marked families lies over the triangle of the
morphisms under them. -/
theorem isFirstMarkedLift_partTriangle {A B C : coveringClass.{w + 1}.Wide}
    (hA : IsFirstMarked A.fam) (hB : IsFirstMarked B.fam) (hC : IsFirstMarked C.fam)
    {X Y Z : SurfaceFamilies.{w + 1}} (eA : forgetFam.obj A.fam = X)
    (eB : forgetFam.obj B.fam = Y) (eC : forgetFam.obj C.fam = Z) {f₀ : X ⟶ Y} {g₀ : Y ⟶ Z}
    {f : A ⟶ B} {g : B ⟶ C} (hf : forgetFam.map f.1 ≍ f₀) (hg : forgetFam.map g.1 ≍ g₀)
    (h₀ : 0 < A.fam.1) (h₁ : 0 < B.fam.1) (h₂ : 0 < C.fam.1) :
    IsFirstMarkedLift (partTriangle (P := coveringPart.{w}) (X := ⟨A, trivial⟩)
        (Y := ⟨B, trivial⟩) (Z := ⟨C, trivial⟩) f g (Path.refl (f ≫ g))).simplex
      (OperadicNerve.triangle f₀ g₀ (Path.refl (f₀ ≫ g₀))) := by
  subst eA eB eC
  obtain rfl := eq_of_heq hf
  obtain rfl := eq_of_heq hg
  refine ⟨(nerveMap_triangle continuous_val _ _ _).trans
    (OperadicNerve.triangle_congr rfl rfl fun _ => forgetFam.map_comp f.1 g.1), fun v => ?_,
    fun v => ?_⟩
  all_goals
    obtain ⟨j, rfl⟩ : ∃ j, v = SimplexCategory.const ⦋0⦌ ⦋2⦌ j :=
      ⟨_, SimplexCategory.eq_const_of_zero v⟩
    fin_cases j
  exacts [hA, hB, hC, h₀, h₁, h₂]

end FactorizationHomology.Bridge

end
