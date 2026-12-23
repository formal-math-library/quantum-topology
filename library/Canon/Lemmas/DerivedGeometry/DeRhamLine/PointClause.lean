import Canon.Lemmas.DerivedGeometry.AffineSheaves.InitialPoint
import Canon.Lemmas.DerivedGeometry.DG.ModuleFamilyLifts
import Canon.Lemmas.DerivedGeometry.QCohPullback
import Canon.Lemmas.InfinityCat.CoreflectionFibre
import Canon.Lemmas.InfinityCat.StronglyInitialInvariant

/-!
# D-modules on the spectrum of the ground ring are complexes

When dg algebras model animated algebras, the animated algebra of the ground ring is strongly
initial, so the spaces of points of its spectrum are contractible, and so are those of the de Rham
prestack.  Every dg point over the ground ring is then strongly initial, and pullback along any
map from the spectrum followed by evaluation at the identity is evaluation at such a point.

## Main results

* `InfinityCat.IsEquivalence.isStronglyInitial_app`: equivalences preserve strongly initial
  vertices.
* `DerivedGeometry.Prestack.isEquivalence_pullback_evaluation_ground`: D-modules on the spectrum
  of the ground ring are the modules over it, as a symmetric monoidal family.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet
  MorphismProperty

namespace InfinityCat

/-- An equivalence of quasicategories preserves strongly initial vertices. -/
theorem IsEquivalence.isStronglyInitial_app {X Y : SSet.{u}} {F : X ⟶ Y} (hF : IsEquivalence F)
    {x : X _⦋0⦌} (hx : IsStronglyInitial x) : IsStronglyInitial (F.app _ x) := by
  obtain ⟨hX, hY, G, ⟨H, hH₀, hH₁, hH⟩, h'⟩ := hF
  have hG : IsEquivalence G := ⟨hY, hX, F, h'.symm, AreNaturallyEquivalent.symm ⟨H, hH₀, hH₁, hH⟩⟩
  let c := SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ H)
  obtain ⟨I⟩ := (hH x).nonempty_invStruct
  have h₀ : X.δ 1 c = x := by
    refine (δ_yonedaEquiv_eq_app _ 1).trans
      (Eq.trans ?_ (congrArg (fun φ : X ⟶ X => φ.app _ x) hH₀))
    refine congrArg (H.app _) (Prod.ext ?_ ?_)
    · exact SSet.const_app_vertex (Z := Δ[1]) x _
    · exact SSet.stdSimplex.ext _ _ fun _ => rfl
  have h₁ : X.δ 0 c = G.app _ (F.app _ x) := by
    refine (δ_yonedaEquiv_eq_app _ 0).trans
      (Eq.trans ?_ (congrArg (fun φ : X ⟶ X => φ.app _ x) hH₁))
    refine congrArg (H.app _) (Prod.ext ?_ ?_)
    · exact SSet.const_app_vertex (Z := Δ[1]) x _
    · exact SSet.stdSimplex.ext _ _ fun _ => rfl
  exact hG.isStronglyInitial_of_app (hx.of_invStruct (I.ofEq (hom' := Edge.mk c h₀ h₁) rfl))

end InfinityCat

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k]

omit [Algebra ℚ k] in
/-- The spaces of points of the spectrum of the ground ring are contractible, if dg algebras
model animated algebras. -/
theorem trivialFibrations_spec_ground (hT : InfinityCat.IsEquivalence (toAnimated k)) :
    SSet.trivialFibrations
      (Spec ((toAnimated k).app _ (algebraVertex (groundSemifree k)))).proj :=
  have := animatedAlgebras.quasicategory k
  InfinityCat.HomInitial.trivialFibrations_forget
    (hT.isStronglyInitial_app (isStronglyInitial_groundSemifree k)).isHomInitial

/-- D-modules on the spectrum of the ground ring are the modules over it: pullback along any map
to the de Rham prestack, followed by evaluation at the identity, is an equivalence. -/
theorem isEquivalence_pullback_evaluation_ground (hT : InfinityCat.IsEquivalence (toAnimated k))
    (q : Spec ((toAnimated k).app _ (algebraVertex (groundSemifree k))) ⟶
      deRham (Spec ((toAnimated k).app _ (algebraVertex (groundSemifree k))))) :
    InfinityCat.IsEquivalence (pullback q ≫
      evaluation (Spec ((toAnimated k).app _ (algebraVertex (groundSemifree k))))
        (Spec.dgIdentityPoint (algebraVertex (groundSemifree k)))) := by
  let P := Spec ((toAnimated k).app _ (algebraVertex (groundSemifree k)))
  let y : (dgPoints (deRham P) : SSet.{u + 1}) _⦋0⦌ :=
    (dgPointsMap q).app _ (Spec.dgIdentityPoint (algebraVertex (groundSemifree k)))
  have h : pullback q ≫ evaluation P (Spec.dgIdentityPoint (algebraVertex (groundSemifree k))) =
      evaluation (deRham P) y := by
    refine (cancel_mono (Mod _).ι).1 ?_
    let x := Spec.dgIdentityPoint (algebraVertex (groundSemifree k))
    refine (Category.assoc _ _ _).trans ((congrArg (pullback q ≫ ·) (Subcomplex.lift_ι _ _)).trans
      (Eq.trans ?_ (Subcomplex.lift_ι _ _).symm))
    rw [InfinityCat.coCartesianSectionsEval, InfinityCat.coCartesianSectionsEval]
    have h₁ : pullback q ≫ (QCohTensor P).ι ≫ fst _ _ = ((QCohTensor (deRham P)).ι ≫ fst _ _) ≫
        (MonoidalClosed.pre (dgPointsMap q)).app (moduleFamily k) := by
      rw [reassoc_of% (pullback_ι q), whiskerRight_fst, Category.assoc]
    have h₂ : pullback q ≫ lift (SSet.const x) (𝟙 _) =
        lift (SSet.const x) (𝟙 _) ≫ (dgPoints P : SSet.{u + 1}) ◁ pullback q := by
      rw [comp_lift, SSet.comp_const, Category.comp_id, lift_whiskerLeft, Category.id_comp]
    refine ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₂).trans
      (Category.assoc _ _ _))).trans ?_
    refine (congrArg (lift (SSet.const x) (𝟙 _) ≫ ·)
      ((MonoidalClosed.uncurry_natural_left _ _).symm.trans
        ((congrArg MonoidalClosed.uncurry h₁).trans
          (MonoidalClosed.uncurry_pre_app _ _ (dgPointsMap q))))).trans ?_
    rw [← Category.assoc, lift_whiskerRight, SSet.const_comp]
    rfl
  rw [h]
  exact isEquivalence_evaluation_of_isStronglyInitial (isCoCartesianFibration_moduleFamilyProj k) _
    ((isStronglyInitial_dgPoint_iff _
      (trivialFibrations_deRham _ (trivialFibrations_spec_ground hT)) y).1
        (isStronglyInitial_groundSemifree k))

end DerivedGeometry.Prestack
