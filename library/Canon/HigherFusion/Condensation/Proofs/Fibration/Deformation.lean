import Canon.HigherFusion.Condensation.Proofs.Fibration.MapsOver

/-!
# Right deformation retracts

A monomorphism `ι : A ⟶ X` of multi-simplicial spaces is a right deformation retract when there
are a retraction `r` of `X` onto `A` and a cylinder on `X` in the first index from the identity to
`r ≫ ι` which is constant on `A`.  The deformation need not lie over any base: relative
restriction along `ι` over every right fibration is trivial, since `ι` is then a retract of a
cobase change of a right end of a cylinder.

## Main results

* `HigherFusion.Condensation.IsRightFibration.restrictsTrivially_of_deformation`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits
open CartesianMonoidalCategory (fst snd lift)

universe u

namespace HigherFusion.Condensation

open Canon

variable {n : ℕ} {A X : MultiSimplicialSpace.{u} (n + 1)}

/-- The map of cylinders of a map of diagrams. -/
abbrev cylinderMap (ι : A ⟶ X) : cylinder A ⟶ cylinder X :=
  (rowShape (fun _ => ⦋0⦌)).obj Δ[1] ◁ ι

/-- The ends of cylinders are natural. -/
@[reassoc]
theorem cylinderEnd_naturality (ι : A ⟶ X) (v : Fin 2) :
    cylinderEnd A v ≫ cylinderMap ι = ι ≫ cylinderEnd X v := by
  have h : rowPoint A = ι ≫ rowPoint X := by
    refine NatTrans.ext (funext fun b => SSet.hom_ext fun m => ?_)
    ext x
    exact Prod.ext (ULift.ext _ _ (funext fun _ => Subsingleton.elim _ _))
      (SSet.stdSimplex.objEquiv.injective (Subsingleton.elim _ _))
  simp only [cylinderEnd, CartesianMonoidalCategory.lift_whiskerLeft,
    CartesianMonoidalCategory.comp_lift, h, Category.id_comp, Category.comp_id, Category.assoc]

/-- The union of the cylinder of a subdiagram with an end of the cylinder is a subdiagram of the
cylinder. -/
theorem mono_desc_cylinder (ι : A ⟶ X) [Mono ι] :
    Mono (pushout.desc (f := ι) (g := cylinderEnd A 1) (cylinderEnd X 1) (cylinderMap ι)
      (cylinderEnd_naturality ι 1).symm) := by
  have : ∀ b, Mono ((pushout.desc (f := ι) (g := cylinderEnd A 1) (cylinderEnd X 1)
      (cylinderMap ι) (cylinderEnd_naturality ι 1).symm).app b) := fun b => by
    have : ∀ m, Mono (((pushout.desc (f := ι) (g := cylinderEnd A 1) (cylinderEnd X 1)
        (cylinderMap ι) (cylinderEnd_naturality ι 1).symm).app b).app m) := fun m => by
      have hp := ((IsPushout.of_hasPushout ι (cylinderEnd A 1)).map
        ((evaluation _ SSet.{u}).obj b)).map ((evaluation SimplexCategoryᵒᵖ (Type u)).obj m)
      have hι : Function.Injective ((ι.app b).app m) := (mono_iff_injective _).1 inferInstance
      have hsec : ∀ {Y : MultiSimplicialSpace.{u} (n + 1)} (a : (Y.obj b).obj m),
          ((cylinderProj Y).app b).app m (((cylinderEnd Y 1).app b).app m a) = a := fun _ => rfl
      have : Mono (((cylinderEnd X 1).app b).app m) := (mono_iff_injective _).2 fun x x' h =>
        (hsec x).symm.trans ((congrArg _ h).trans (hsec x'))
      refine Types.mono_of_isPushout_of_isPullback hp
        (r' := ((cylinderEnd X 1).app b).app m) (b' := ((cylinderMap ι).app b).app m) ?_ ?_ ?_ ?_
      · refine (Types.isPullback_iff _ _ _ _).2 ⟨?_, ?_, ?_⟩
        · exact NatTrans.congr_app (NatTrans.congr_app (cylinderEnd_naturality ι 1).symm b) m
        · rintro a a' ⟨-, h⟩
          exact (hsec a).symm.trans ((congrArg _ h).trans (hsec a'))
        · rintro x ⟨u, a⟩ h
          refine ⟨a, (congrArg Prod.snd h : x = _).symm, ?_⟩
          exact Prod.ext (congrArg Prod.fst h :) rfl
      · exact NatTrans.congr_app (NatTrans.congr_app (pushout.inl_desc _ _ _) b) m
      · exact NatTrans.congr_app (NatTrans.congr_app (pushout.inr_desc _ _ _) b) m
      · rintro ⟨u, a⟩ ⟨u', a'⟩ _ _ h
        exact Prod.ext (congrArg Prod.fst h :) (hι (congrArg Prod.snd h :))
    exact NatTrans.mono_of_mono_app _
  exact NatTrans.mono_of_mono_app _

namespace IsRightFibration

variable {E B : MultiSimplicialSpace.{u} (n + 1)} {p : E ⟶ B} (hp : IsRightFibration p)
  (hB : IsInjectivelyFibrant B)

include hp hB

/-- Relative restriction along the inclusion of the cylinder of a subdiagram and of a right end
into the cylinder is trivial. -/
theorem restrictsTrivially_desc_cylinder (ι : A ⟶ X) [Mono ι] :
    RestrictsTrivially p (pushout.desc (f := ι) (g := cylinderEnd A 1) (cylinderEnd X 1)
      (cylinderMap ι) (cylinderEnd_naturality ι 1).symm) := by
  have := mono_desc_cylinder ι
  refine RestrictsTrivially.of_comp hp.isInjectiveFibration hB
    (RestrictsTrivially.of_isPushout (IsPushout.of_hasPushout ι (cylinderEnd A 1))
      (hp.restrictsTrivially_cylinderEnd hB A)) ?_
  rw [pushout.inl_desc]
  exact hp.restrictsTrivially_cylinderEnd hB X

/-- Relative restriction along a right deformation retract is trivial. -/
theorem restrictsTrivially_of_deformation (ι : A ⟶ X) [Mono ι] (r : X ⟶ A) (hr : ι ≫ r = 𝟙 A)
    (H : cylinder X ⟶ X) (h₀ : cylinderEnd X 0 ≫ H = 𝟙 X) (h₁ : cylinderEnd X 1 ≫ H = r ≫ ι)
    (hA : cylinderMap ι ≫ H = cylinderProj A ≫ ι) : RestrictsTrivially p ι := by
  let Q := pushout ι (cylinderEnd A 1)
  let j : Q ⟶ cylinder X := pushout.desc (cylinderEnd X 1) (cylinderMap ι)
    (cylinderEnd_naturality ι 1).symm
  let q : Q ⟶ A := pushout.desc r (cylinderProj A) (hr.trans (cylinderEnd_proj A 1).symm)
  have wq : j ≫ H = q ≫ ι := pushout.hom_ext
    (by simp only [j, q, pushout.inl_desc_assoc, h₁])
    (by simp only [j, q, pushout.inr_desc_assoc, hA])
  have hcob : RestrictsTrivially p (pushout.inr j q) :=
    RestrictsTrivially.of_isPushout (IsPushout.of_hasPushout j q).flip
      (hp.restrictsTrivially_desc_cylinder hB ι)
  refine RestrictsTrivially.of_retract (f := ι) (g := pushout.inr j q) ?_ hcob
  refine ⟨Arrow.homMk (𝟙 A) (cylinderEnd X 0 ≫ pushout.inl j q) ?_,
    Arrow.homMk (𝟙 A) (pushout.desc H ι wq) ?_, ?_⟩
  · change 𝟙 A ≫ pushout.inr j q = ι ≫ cylinderEnd X 0 ≫ pushout.inl j q
    rw [Category.id_comp, ← cylinderEnd_naturality_assoc,
      show cylinderMap ι = pushout.inr ι (cylinderEnd A 1) ≫ j from (pushout.inr_desc _ _ _).symm,
      Category.assoc, pushout.condition, ← Category.assoc (pushout.inr ι (cylinderEnd A 1)) q,
      show pushout.inr ι (cylinderEnd A 1) ≫ q = cylinderProj A from pushout.inr_desc _ _ _,
      cylinderEnd_proj_assoc]
  · change 𝟙 A ≫ ι = pushout.inr j q ≫ pushout.desc H ι wq
    rw [Category.id_comp, pushout.inr_desc]
  · ext1
    · exact Category.id_comp _
    · change (cylinderEnd X 0 ≫ pushout.inl j q) ≫ pushout.desc H ι wq = 𝟙 X
      rw [Category.assoc, pushout.inl_desc, h₀]

end IsRightFibration

end HigherFusion.Condensation
