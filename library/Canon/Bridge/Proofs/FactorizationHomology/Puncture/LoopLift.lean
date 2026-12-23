/-
The loop of two discs near a puncture as an isotopy in the punctured surface.
-/
import Canon.FactorizationHomology.PunctureLoop
import Canon.Lemmas.FactorizationHomology.PunctureLift

/-!
# The loop near a puncture in the punctured surface

The two discs of the loop near the centre of a chart never meet the centre, so for a surface
embedded onto its complement the loop is the image of an isotopy of two discs in that surface,
which starts and ends at two discs attached one after the other along the collar.

* `FactorizationHomology.Bridge.Puncture.exists_loopPath`.
-/

open CategoryTheory Set InfinityCat InfinityCat.OperadicNerve
open FactorizationHomology.IncreasingMap (mix bounded beyond)

noncomputable section

namespace FactorizationHomology.Bridge.Puncture

universe u

open Surface Mfld2Op

variable {S S' : Surface.{u} false} {e : Surface.plane.{u} false ⟶ S} {j : S' ⟶ S}
  {c : Surface.plane.{u} false ⟶ S'}

/-- The discs near the centre of a chart miss the centre. -/
theorem range_nearComponent_subset (h : IsPlaneBesidePuncture e j c) (a₁ b a₂ : IncreasingMap)
    (θ : ℝ) (i : Fin 2) :
    range (Hom.toContinuousMap (nearComponent e a₁ b a₂ θ i)) ⊆
      range (Hom.toContinuousMap j) := by
  have h0 : sqDist (ModelDisk.ofPlane.{u} 0) = 0 := by
    simp only [sqDist, ModelDisk.toPlane_ofPlane]
    simp
  have hp : ∀ q : Surface.plane.{u} false,
      sqDist ((Surface.forget false).map punctureMap.{u} q) ≠ 0 := fun q =>
    ne_of_eq_of_ne (sqDist_punctureMap q) (by positivity)
  fin_cases i
  · have := range_comp_subset h.1 (planeProd a₁ b ≫ punctureMap) fun x hx =>
      hp _ ((congrArg sqDist ((forget_map_comp_apply _ _ x).symm.trans hx)).trans h0)
    rw [Category.assoc] at this
    exact this
  · have := range_comp_subset h.1 ((planeRot (-θ) ≫ planeProd a₂ b ≫ punctureMap) ≫ planeRot θ)
      fun x hx => by
        refine hp ((Surface.forget false).map (planeProd a₂ b)
          ((Surface.forget false).map (planeRot (-θ)) x))
          (Eq.trans ?_ ((sqDist_planeRot θ _).symm.trans ((congrArg sqDist
            ((forget_map_comp_apply _ (planeRot θ) x).symm.trans hx)).trans h0)))
        exact congrArg sqDist ((forget_map_comp_apply _ (planeProd _ _ ≫ punctureMap) x).trans
          (forget_map_comp_apply _ punctureMap _)).symm
    simp only [Category.assoc] at this
    exact this

/-- The discs of the loop move continuously. -/
theorem continuous_loopComponent (e : Surface.plane.{u} false ⟶ S) (i : Fin 2) :
    Continuous fun t : unitInterval => nearComponent e farMap
      (mix (LoopTime.shrink t) IncreasingMap.id bounded)
      (mix (LoopTime.shrink t) beyond nearMap) (LoopTime.angle t) i := by
  have hcomp : ∀ {X Y Z : Surface.{u} false} {f : unitInterval → (X ⟶ Y)}
      {g : unitInterval → (Y ⟶ Z)}, Continuous f → Continuous g →
      Continuous fun t => f t ≫ g t := fun hf hg =>
    (Surface.continuous_comp false _ _ _).comp (hf.prodMk hg)
  have hs : Continuous fun t : unitInterval => LoopTime.shrink t :=
    LoopTime.continuous_shrink.comp continuous_subtype_val
  have hθ : Continuous fun t : unitInterval => LoopTime.angle t :=
    LoopTime.continuous_angle.comp continuous_subtype_val
  have hm : ∀ a b : IncreasingMap,
      Continuous fun q : unitInterval × ℝ => mix (LoopTime.shrink (q.1 : ℝ)) a b q.2 :=
    fun a b => (IncreasingMap.continuous_mix a b).comp
      ((hs.comp continuous_fst).prodMk continuous_snd)
  fin_cases i
  · exact hcomp (continuous_planeProd (fun _ => farMap) _
      (farMap.contDiff.continuous.comp continuous_snd) (hm _ _)) continuous_const
  · exact hcomp (continuous_planeRot.comp hθ.neg)
      (hcomp (continuous_planeProd _ _ (hm _ _) (hm _ _))
        (hcomp continuous_const (hcomp (continuous_planeRot.comp hθ) continuous_const)))

/-- Two discs attached one after the other along the collar are the start of the loop. -/
theorem discsHom_comp_attach (h : IsPlaneBesidePuncture e j c) (hc : IsProperAtEnd c) :
    (discsHom S' ≫ attachLeftHom c hc ≫ attachHom c hc) ≫ singleHom j = twoNearLoop e 0 := by
  have hs : LoopTime.shrink 0 = 0 := LoopTime.shrink_of_le le_rfl
  have ha : LoopTime.angle 0 = 0 := LoopTime.angle_of_le (by norm_num)
  have hrot : ∀ θ : ℝ, θ = 0 → planeRot.{u} θ = 𝟙 _ := fun θ h' =>
    planeRot_eq_id (by simp [h']) (by simp [h'])
  rw [attachLeftHom_comp_attachHom]
  refine Subtype.ext (funext fun i => ?_)
  fin_cases i <;> refine congrArg Sum.inr (Sigma.ext rfl (heq_of_eq ?_))
  · refine (congrArg (· ≫ j) (Category.id_comp _)).trans ?_
    change (planeProd farMap IncreasingMap.id ≫ c) ≫ j =
      planeProd farMap (mix (LoopTime.shrink 0) IncreasingMap.id bounded) ≫ punctureMap ≫ e
    rw [hs, IncreasingMap.mix_zero, Category.assoc, h.2]
  · refine (congrArg (· ≫ j) (Category.id_comp _)).trans ?_
    change (planeProd beyond IncreasingMap.id ≫ c) ≫ j = planeRot (-(LoopTime.angle 0)) ≫
      planeProd (mix (LoopTime.shrink 0) beyond nearMap)
        (mix (LoopTime.shrink 0) IncreasingMap.id bounded) ≫ punctureMap ≫
          planeRot (LoopTime.angle 0) ≫ e
    rw [hs, IncreasingMap.mix_zero, IncreasingMap.mix_zero, hrot _ ha, hrot _ (by simp [ha]),
      Category.id_comp, Category.id_comp, Category.assoc, h.2]

/-- The loop near the centre is the image of an isotopy of two discs attached to the punctured
surface. -/
theorem exists_loopPath (h : IsPlaneBesidePuncture e j c) (hc : IsProperAtEnd c) :
    ∃ γ : Path (discsHom S' ≫ attachLeftHom c hc ≫ attachHom c hc)
      (discsHom S' ≫ attachLeftHom c hc ≫ attachHom c hc),
      ∀ t, γ t ≫ singleHom j = twoNearLoop e t := by
  choose g hg hgj using fun i => Surface.exists_continuous_lift j _ (continuous_loopComponent e i)
    fun _ => range_nearComponent_subset h _ _ _ _ i
  have hne : ∀ (t : unitInterval) (i i' : Fin 2), i < i' → ∀ x x',
      (Surface.forget false).map (g i t) x ≠ (Surface.forget false).map (g i' t) x' := by
    intro t i i' hii' x x' he
    obtain ⟨rfl, rfl⟩ := Disk2Op.fin_two_lt hii'
    have hx := congrArg ((Surface.forget false).map j) he
    refine nearComponent_ne e (nearDisjoint_loop t) x x' ?_
    exact ((congrArg (fun f : twoPlanes.2 0 ⟶ S => (Surface.forget false).map f x)
      (hgj 0 t)).symm.trans (forget_map_comp_apply _ j x)).trans
      (hx.trans ((forget_map_comp_apply _ j x').symm.trans
        (congrArg (fun f : twoPlanes.2 1 ⟶ S => (Surface.forget false).map f x') (hgj 1 t))))
  let γ : unitInterval → (twoPlanes.{u} ⟶ single S') := fun t =>
    Fam.Hom.ofIndexed (fun _ => 0) (fun i => g i t) (fun _ => injective_forget_false_map _)
      fun i i' hii' x x' => Fam.sigma_mk_ne (hne t i i' hii' x x')
  have hγ : ∀ t, γ t ≫ singleHom j = twoNearLoop e t := fun t =>
    Subtype.ext (funext fun i => congrArg Sum.inr (Sigma.ext rfl (heq_of_eq (hgj i t))))
  refine ⟨⟨⟨γ, Fam.Hom.continuous_ofIndexed (X := twoPlanes) (Y := single S') (fun _ => 0)
    (fun t i => g i t) _ _ hg⟩, ?_, ?_⟩, hγ⟩
  · exact eq_of_comp_singleHom j ((hγ 0).trans (discsHom_comp_attach h hc).symm)
  · exact eq_of_comp_singleHom j ((hγ 1).trans ((twoNearLoop_one e).trans
      (discsHom_comp_attach h hc).symm))

end FactorizationHomology.Bridge.Puncture

end
