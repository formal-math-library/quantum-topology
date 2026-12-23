import Canon.Lemmas.DefectTQFT.Gray.Slide.BallCalculus

/-!
# The mate of the 3-morphisms between two 2-morphisms

The two U-bends turn the sphere of `X` and `Y` into the sphere of the daggers of `Y` and `X`.
This mate satisfies the first equation of the slide by the zigzag identity of `Y`, and what
follows a strip and a coevaluation is determined by it.  The second equation of the slide is the
first one at the daggers as soon as the mate of the mate is the identification.

## Main definitions

* `DefectTQFT.DualGrayBordisms.mate`.

## Main results

* `DefectTQFT.DualGrayBordisms.stripLeft_before_coev`: the first equation of the slide.
* `DefectTQFT.DualGrayBordisms.stripRight_before_coev_cancel`.
* `DefectTQFT.DualGrayBordisms.exists_slide`: both equations from the mate of the mate.
-/

universe w uc v u u₀

open CategoryTheory MonoidalCategory

namespace DefectTQFT.DualGrayBordisms

open GrayBordisms

variable {C : Type uc} [Category.{w} C] [MonoidalCategory C] [BraidedCategory C]
  (B : DualGrayBordisms.{w, uc, v, u, u₀} C) {a b : B.Obj} {f g : B.Hom₁ a b}

/-- The mate of the 3-morphisms between two 2-morphisms. -/
def mate (hB : B.toGrayBordisms.IsCoherent) (X Y : B.Hom₂ f g) :
    B.sphere X Y ⟶ B.sphere (B.dagger Y) (B.dagger X) :=
  B.hcompStripLeft (B.dagger X) ≫ B.hcompStripRight (B.dagger Y) ≫
    B.before (B.castBall (hB.id_comp₂ _) rfl
      (B.hcompBalls (B.coevBall X) (B.idBall (B.dagger Y)))) ≫
    B.after (B.castBall (hB.comp₂_assoc _ _ _).symm (hB.comp₂_id _)
      (B.hcompBalls (B.idBall (B.dagger X)) (B.evBall Y)))

/-- The first equation of the slide, by the zigzag identity. -/
theorem stripLeft_before_coev (hB : B.toGrayBordisms.IsCoherent) (X Y : B.Hom₂ f g)
    (hz : ∀ (e : B.comp₂ (B.comp₂ Y (B.dagger Y)) Y = B.comp₂ Y (B.comp₂ (B.dagger Y) Y))
      (e₀ : B.comp₂ Y (B.id₂ g) = Y) (e₁ : B.comp₂ (B.id₂ f) Y = Y),
      B.castBall e₀ e₁ (B.vcompBalls (B.hcompBalls (B.idBall Y) (B.coevBall Y))
        (B.castBall e rfl (B.hcompBalls (B.evBall Y) (B.idBall Y)))) = B.idBall Y) :
    B.hcompStripLeft (B.dagger X) ≫ B.before (B.coevBall X) =
      B.mate hB X Y ≫ B.hcompStripRight Y ≫ B.before (B.coevBall Y) := by
  symm
  simp only [mate, Category.assoc]
  rw [reassoc_of% hB.after_hcompStripRight, hB.after_before,
    reassoc_of% hB.before_hcompStripRight, reassoc_of% hB.hcompStripRight_hcompStripRight,
    reassoc_of% hB.before_before, reassoc_of% hB.after_before, reassoc_of% hB.before_before,
    hB.after_after]
  congr 1
  have hXX := (hB.comp₂_id (B.comp₂ (B.dagger X) X)).symm
  have hP : B.vcompBalls (B.vcompBalls (B.coevBall Y) (B.hcompBalls (B.castBall (hB.id_comp₂ _) rfl
        (B.hcompBalls (B.coevBall X) (B.idBall (B.dagger Y)))) (B.idBall Y)))
      (B.castBall (hB.comp₂_assoc _ _ _).symm rfl (B.idBall _)) =
      B.vcompBalls (B.castBall rfl hXX (B.coevBall X))
        (B.hcompBalls (B.idBall (B.comp₂ (B.dagger X) X)) (B.coevBall Y)) := by
    apply eq_of_heq
    have h₁ : HEq (B.hcompBalls (B.castBall (hB.id_comp₂ _) rfl
          (B.hcompBalls (B.coevBall X) (B.idBall (B.dagger Y)))) (B.idBall Y))
        (B.hcompBalls (B.coevBall X) (B.idBall (B.comp₂ (B.dagger Y) Y))) :=
      (hcompBalls_heq (hB.id_comp₂ _).symm rfl rfl rfl (castBall_heq _ _ _) HEq.rfl).trans
        ((castBall_heq _ _ _).symm.trans (heq_of_eq ((hB.hcompBalls_assoc _ _ _).trans
          (congrArg _ (hB.hcompBalls_idBall _ _)))))
    have h₂ := vcompBalls_heq (hB.id_comp₂ _).symm (hB.id_comp₂ _).symm
      (hB.comp₂_assoc _ _ _) (hB.idBall_hcompBalls (B.coevBall Y)).symm h₁
    rw [hB.vcompBalls_hcompBalls, hB.idBall_vcompBalls, hB.vcompBalls_idBall] at h₂
    refine ((vcompBalls_heq rfl rfl (hB.comp₂_assoc _ _ _).symm HEq.rfl
      ((castBall_heq _ _ _).trans (idBall_heq (hB.comp₂_assoc _ _ _).symm))).trans
      (heq_of_eq (hB.vcompBalls_idBall _))).trans (h₂.trans ?_)
    refine .trans (heq_of_eq ?_) (vcompBalls_heq (hB.comp₂_id _) rfl rfl
      ((hB.hcompBalls_idBall_id _).trans (castBall_heq _ _ _).symm) HEq.rfl)
    rw [hB.vcompBalls_hcompBalls, hB.vcompBalls_idBall, hB.idBall_vcompBalls]
  rw [hP, ← hB.before_before, Category.assoc, ← reassoc_of% hB.hcompStripRight_after,
    hB.hcompStripRight_id]
  simp only [Category.assoc]
  rw [reassoc_of% hB.after_after, reassoc_of% hB.after_before, reassoc_of% hB.before_before,
    hB.after_after]
  have hC : B.vcompBalls (B.castBall rfl hXX (B.coevBall X))
      (B.castBall (hB.comp₂_id _).symm rfl (B.idBall (B.comp₂ (B.dagger X) X))) =
      B.coevBall X :=
    eq_of_heq ((vcompBalls_heq rfl (hB.comp₂_id _) rfl (castBall_heq _ _ _)
      (castBall_heq _ _ _)).trans (heq_of_eq (hB.vcompBalls_idBall _)))
  rw [hC]
  refine Eq.trans ?_ (Category.comp_id _)
  congr 1
  refine Eq.trans (congrArg _ ?_) (hB.after_idBall _ _)
  apply eq_of_heq
  have hl : HEq (B.vcompBalls (B.castBall rfl (hB.comp₂_id _).symm
        (B.idBall (B.comp₂ (B.dagger X) Y)))
      (B.hcompBalls (B.idBall (B.comp₂ (B.dagger X) Y)) (B.coevBall Y)))
      (B.hcompBalls (B.idBall (B.dagger X)) (B.hcompBalls (B.idBall Y) (B.coevBall Y))) :=
    (vcompBalls_heq (hB.comp₂_id _).symm rfl rfl ((castBall_heq _ _ _).trans
      (idBall_heq (hB.comp₂_id _).symm)) HEq.rfl).trans
      ((heq_of_eq ((hB.idBall_vcompBalls _).trans
        (congrArg (B.hcompBalls · (B.coevBall Y)) (hB.hcompBalls_idBall _ _).symm))).trans
        ((castBall_heq _ _ _).symm.trans (heq_of_eq (hB.hcompBalls_assoc _ _ _))))
  have hr : HEq (B.vcompBalls (B.castBall rfl (hB.comp₂_assoc _ _ _).symm
        (B.idBall (B.comp₂ (B.comp₂ (B.dagger X) Y) (B.comp₂ (B.dagger Y) Y))))
      (B.hcompBalls (B.castBall (hB.comp₂_assoc _ _ _).symm (hB.comp₂_id _)
        (B.hcompBalls (B.idBall (B.dagger X)) (B.evBall Y))) (B.idBall Y)))
      (B.hcompBalls (B.idBall (B.dagger X)) (B.castBall (hB.comp₂_assoc _ _ _) rfl
        (B.hcompBalls (B.evBall Y) (B.idBall Y)))) :=
    (vcompBalls_heq (hB.comp₂_assoc _ _ _).symm rfl rfl ((castBall_heq _ _ _).trans
      (idBall_heq (hB.comp₂_assoc _ _ _).symm)) HEq.rfl).trans
      ((heq_of_eq (hB.idBall_vcompBalls _)).trans
        ((hcompBalls_heq (hB.comp₂_assoc _ _ _) (hB.comp₂_id _).symm rfl rfl
          (castBall_heq _ _ _) HEq.rfl).trans
          ((castBall_heq _ _ _).symm.trans ((heq_of_eq (hB.hcompBalls_assoc _ _ _)).trans
            (hcompBalls_heq rfl rfl (hB.comp₂_assoc _ _ _) rfl HEq.rfl
              (castBall_heq _ _ _).symm)))))
  refine (vcompBalls_heq ?_ ?_ ?_ hl hr).trans ?_
  · rw [hB.comp₂_id]
  · rw [hB.comp₂_assoc]
  · rw [hB.id_comp₂]
  rw [hB.vcompBalls_hcompBalls, hB.idBall_vcompBalls]
  refine .trans ?_ (heq_of_eq (hB.hcompBalls_idBall _ _))
  exact hcompBalls_heq rfl rfl (hB.comp₂_id _) (hB.id_comp₂ _) HEq.rfl
    ((castBall_heq _ _ _).symm.trans (heq_of_eq (hz (hB.comp₂_assoc _ _ _) (hB.comp₂_id _)
      (hB.id_comp₂ _))))

/-- What follows a strip and a coevaluation is determined by it, by the other zigzag identity. -/
theorem stripRight_before_coev_cancel (hB : B.toGrayBordisms.IsCoherent)
    (h : B.IsDualCoherent) {M : C} {V : B.Hom₂ g f} (Y : B.Hom₂ f g)
    (s s' : M ⟶ B.sphere (B.dagger Y) V)
    (e : s ≫ B.hcompStripRight Y ≫ B.before (B.coevBall Y) =
      s' ≫ B.hcompStripRight Y ≫ B.before (B.coevBall Y)) : s = s' := by
  have key : (B.hcompStripRight (X := B.dagger Y) (X' := V) Y ≫ B.before (B.coevBall Y)) ≫
      B.hcompStripRight (B.dagger Y) ≫
      B.before (B.castBall (hB.id_comp₂ _) rfl (B.idBall (B.comp₂ (B.id₂ g) (B.dagger Y)))) ≫
      B.after (B.castBall (hB.comp₂_assoc _ _ _).symm (hB.comp₂_id _)
        (B.hcompBalls (B.idBall V) (B.evBall Y))) = 𝟙 _ := by
    have hW : B.vcompBalls (B.castBall rfl (hB.comp₂_assoc _ _ _).symm
          (B.idBall (B.comp₂ V (B.comp₂ Y (B.dagger Y)))))
        (B.castBall (hB.comp₂_assoc _ _ _).symm (hB.comp₂_id _)
          (B.hcompBalls (B.idBall V) (B.evBall Y))) =
        B.vcompBalls (B.hcompBalls (B.idBall V) (B.evBall Y))
          (B.castBall rfl (hB.comp₂_id _) (B.idBall (B.comp₂ V (B.id₂ f)))) :=
      eq_of_heq ((vcompBalls_heq rfl (hB.comp₂_assoc _ _ _) (hB.comp₂_id _).symm
        (castBall_heq _ _ _) (castBall_heq _ _ _)).trans
        ((heq_of_eq ((hB.idBall_vcompBalls _).trans (hB.vcompBalls_idBall _).symm)).trans
          (vcompBalls_heq rfl rfl (hB.comp₂_id _) HEq.rfl (castBall_heq _ _ _).symm)))
    rw [Category.assoc, reassoc_of% hB.before_hcompStripRight,
      reassoc_of% hB.hcompStripRight_hcompStripRight, reassoc_of% hB.before_before,
      reassoc_of% hB.after_before, hB.after_after, reassoc_of% hB.before_before, hW,
      ← hB.after_before, ← hB.after_after, Category.assoc,
      reassoc_of% hB.hcompStripRight_after, hB.hcompStripRight_id]
    simp only [Category.assoc]
    rw [reassoc_of% hB.after_before, hB.after_before, reassoc_of% hB.after_before,
      reassoc_of% hB.before_before, reassoc_of% hB.before_before, hB.after_after]
    have hA : B.vcompBalls (B.castBall rfl (hB.comp₂_id _).symm (B.idBall V))
        (B.castBall rfl (hB.comp₂_id _) (B.idBall (B.comp₂ V (B.id₂ f)))) = B.idBall V :=
      eq_of_heq ((vcompBalls_heq (hB.comp₂_id _).symm rfl (hB.comp₂_id _).symm
        ((castBall_heq _ _ _).trans (idBall_heq (hB.comp₂_id _).symm)) (castBall_heq _ _ _)).trans
        ((heq_of_eq (hB.idBall_vcompBalls _)).trans (idBall_heq (hB.comp₂_id _))))
    rw [hA, hB.after_idBall, Category.comp_id]
    refine Eq.trans (congrArg _ ?_) (hB.before_idBall _ _)
    apply eq_of_heq
    have hl : HEq (B.vcompBalls (B.vcompBalls
          (B.castBall (hB.id_comp₂ _) rfl (B.idBall (B.comp₂ (B.id₂ g) (B.dagger Y))))
          (B.hcompBalls (B.coevBall Y) (B.idBall (B.dagger Y))))
        (B.castBall (hB.comp₂_assoc _ _ _).symm rfl
          (B.idBall (B.comp₂ (B.dagger Y) (B.comp₂ Y (B.dagger Y))))))
        (B.hcompBalls (B.coevBall Y) (B.idBall (B.dagger Y))) :=
      (vcompBalls_heq (hB.id_comp₂ _).symm rfl (hB.comp₂_assoc _ _ _).symm
        ((vcompBalls_heq (hB.id_comp₂ _).symm rfl rfl (castBall_heq _ _ _) HEq.rfl).trans
          (heq_of_eq (hB.idBall_vcompBalls _)))
        ((castBall_heq _ _ _).trans (idBall_heq (hB.comp₂_assoc _ _ _).symm))).trans
        (heq_of_eq (hB.vcompBalls_idBall _))
    have hr : HEq (B.vcompBalls (B.hcompBalls (B.idBall (B.dagger Y)) (B.evBall Y))
        (B.castBall (hB.comp₂_id _).symm rfl (B.idBall (B.dagger Y))))
        (B.castBall (hB.comp₂_assoc _ _ _).symm rfl
          (B.hcompBalls (B.idBall (B.dagger Y)) (B.evBall Y))) :=
      ((vcompBalls_heq rfl rfl (hB.comp₂_id _).symm HEq.rfl ((castBall_heq _ _ _).trans
        (idBall_heq (hB.comp₂_id _).symm))).trans (heq_of_eq (hB.vcompBalls_idBall _))).trans
        (castBall_heq _ _ _).symm
    refine (vcompBalls_heq ?_ ?_ ?_ hl hr).trans ?_
    · rw [hB.id_comp₂]
    · rw [hB.comp₂_assoc]
    · rw [hB.comp₂_id]
    exact (castBall_heq _ _ _).symm.trans (heq_of_eq (h.zigzag_dagger Y
      (hB.comp₂_assoc _ _ _).symm (hB.id_comp₂ _) (hB.comp₂_id _)))
  rw [← Category.comp_id s, ← Category.comp_id s', ← key]
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) e).trans (Category.assoc _ _ _))

/-- The slide, when the zigzag identities hold and the mate of the mate rewrites the daggers. -/
theorem exists_slide (hB : B.toGrayBordisms.IsCoherent)
    (hz : ∀ {f g : B.Hom₁ a b} (Y : B.Hom₂ f g)
      (e : B.comp₂ (B.comp₂ Y (B.dagger Y)) Y = B.comp₂ Y (B.comp₂ (B.dagger Y) Y))
      (e₀ : B.comp₂ Y (B.id₂ g) = Y) (e₁ : B.comp₂ (B.id₂ f) Y = Y),
      B.castBall e₀ e₁ (B.vcompBalls (B.hcompBalls (B.idBall Y) (B.coevBall Y))
        (B.castBall e rfl (B.hcompBalls (B.evBall Y) (B.idBall Y)))) = B.idBall Y)
    (X Y : B.Hom₂ f g)
    (e : B.sphere X Y = B.sphere (B.dagger (B.dagger X)) (B.dagger (B.dagger Y)))
    (hm : B.mate hB X Y ≫ B.mate hB (B.dagger Y) (B.dagger X) = eqToHom e) :
    ∃ ρ : B.sphere X Y ⟶ B.sphere (B.dagger Y) (B.dagger X),
      B.hcompStripLeft (B.dagger X) ≫ B.before (B.coevBall X) =
          ρ ≫ B.hcompStripRight Y ≫ B.before (B.coevBall Y) ∧
      ρ ≫ B.hcompStripLeft (B.dagger (B.dagger Y)) ≫ B.before (B.coevBall (B.dagger Y)) =
        eqToHom e ≫ B.hcompStripRight (B.dagger X) ≫ B.before (B.coevBall (B.dagger X)) :=
  ⟨B.mate hB X Y, B.stripLeft_before_coev hB X Y (hz Y), by
    rw [B.stripLeft_before_coev hB (B.dagger Y) (B.dagger X) (hz _), reassoc_of% hm]⟩

end DefectTQFT.DualGrayBordisms
