import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.LeftFibration
import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.ToPrestack
import Canon.Lemmas.InfinityCat.CoCartesianSectionsUniversal
import Canon.Lemmas.InfinityCat.CompactObjects.EventuallyTrivial
import Canon.Lemmas.InfinityCat.LeftAnodyneHomotopy
import Canon.Lemmas.LanglandsStatement.CentralTwistFixtures

/-!
# The map of a prestack in groupoids to its de Rham prestack

A point of a prestack `Y` over an algebra `R` restricts to the reduced quotient of `R`.  On the
points this is the end of a lift of the homotopy of the maps `R ⟶ R_red`, and such lifts are unique
up to homotopy.  So there is a map `Y ⟶ Y_dR`, natural in `Y` up to homotopy.

## Main definitions and results

* `DerivedGeometry.ClassicalPrestack.toDeRham Y`: the map `Y ⟶ Y_dR`.
* `DerivedGeometry.ClassicalPrestack.areNaturallyEquivalentOver_toDeRham`: it is natural.
-/

universe u v

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat

noncomputable section

namespace DerivedGeometry

section Lifts

variable {P Q A B : SSet.{v}} {p : P ⟶ B} {q : Q ⟶ B} {o : B ⟶ A} {r : A ⟶ B}
  {θ : B ⊗ Δ[1] ⟶ B}

/-- A left fibration maps to its pullback along the end of a homotopy from the identity. -/
theorem exists_lift_fibreProduct (hp : leftFibrations p) (h₀ : ι₀ ≫ θ = 𝟙 B)
    (h₁ : ι₁ ≫ θ = o ≫ r) : ∃ (t : P ⟶ (fibreProduct p r : SSet.{v})) (H : P ⊗ Δ[1] ⟶ P),
      H ≫ p = p ▷ Δ[1] ≫ θ ∧ ι₀ ≫ H = 𝟙 P ∧ ι₁ ≫ H = t ≫ (fibreProduct p r).ι ≫ fst _ _ ∧
        t ≫ (fibreProduct p r).ι ≫ snd _ _ = p ≫ o := by
  obtain ⟨H, hH, H₀⟩ := leftFibrations.exists_homotopy_lift₀ hp (p ▷ Δ[1] ≫ θ) (𝟙 _)
    (by rw [ι₀_comp_assoc, h₀, Category.id_comp, Category.comp_id])
  obtain ⟨t, ht, ht'⟩ := (isPullback_fibreProduct p r).exists_lift (ι₁ ≫ H) (p ≫ o) (by
    rw [Category.assoc, hH, ι₁_comp_assoc, h₁, Category.assoc])
  exact ⟨t, H, hH, H₀, ht.symm, ht'⟩

/-- Such maps are natural up to a homotopy over the base. -/
theorem exists_homotopy_fibreProduct (hq : leftFibrations q) {f : P ⟶ Q} (hf : f ≫ q = p)
    (h₁ : ι₁ ≫ θ = o ≫ r) {t : P ⟶ (fibreProduct p r : SSet.{v})} {H : P ⊗ Δ[1] ⟶ P}
    (hH : H ≫ p = p ▷ Δ[1] ≫ θ) (H₀ : ι₀ ≫ H = 𝟙 P)
    (H₁ : ι₁ ≫ H = t ≫ (fibreProduct p r).ι ≫ fst _ _)
    (ht : t ≫ (fibreProduct p r).ι ≫ snd _ _ = p ≫ o)
    {s : Q ⟶ (fibreProduct q r : SSet.{v})} {K : Q ⊗ Δ[1] ⟶ Q}
    (hK : K ≫ q = q ▷ Δ[1] ≫ θ) (K₀ : ι₀ ≫ K = 𝟙 Q)
    (K₁ : ι₁ ≫ K = s ≫ (fibreProduct q r).ι ≫ fst _ _)
    (hs : s ≫ (fibreProduct q r).ι ≫ snd _ _ = q ≫ o)
    {g : (fibreProduct p r : SSet.{v}) ⟶ (fibreProduct q r : SSet.{v})}
    (hg₁ : g ≫ (fibreProduct q r).ι ≫ fst _ _ = (fibreProduct p r).ι ≫ fst _ _ ≫ f)
    (hg₂ : g ≫ (fibreProduct q r).ι ≫ snd _ _ = (fibreProduct p r).ι ≫ snd _ _) :
    ∃ h : P ⊗ Δ[1] ⟶ (fibreProduct q r : SSet.{v}),
      h ≫ (fibreProduct q r).ι ≫ snd _ _ = fst _ _ ≫ p ≫ o ∧ ι₀ ≫ h = f ≫ s ∧
        ι₁ ≫ h = t ≫ g := by
  have : Mono (ι₀ : P ⟶ P ⊗ Δ[1]) := mono_of_mono_fac (ι₀_fst _)
  obtain ⟨L, L₀, L₁, hL, -⟩ := leftFibrations.exists_homotopy_of_leftAnodyne hq ι₀
    (InfinityCat.leftAnodyne_ι₀ P) (f ▷ Δ[1] ≫ K) (H ≫ f)
    (by rw [ι₀_comp_assoc, K₀, Category.comp_id, reassoc_of% H₀])
    (by rw [Category.assoc, hK, ← comp_whiskerRight_assoc, hf, Category.assoc, hf, hH])
  let G := ι₁ ▷ Δ[1] ≫ L
  have hG : G ≫ q = (fst _ _ ≫ p ≫ o) ≫ r := by
    change (_ ≫ L) ≫ q = _
    rw [Category.assoc, hL, whiskerRight_fst_assoc, Category.assoc, hK, ι₁_comp_assoc,
      ι₁_comp_assoc, h₁, ← Category.assoc f, hf, Category.assoc, Category.assoc]
  obtain ⟨h, e₁, e₂⟩ := (isPullback_fibreProduct q r).exists_lift G (fst _ _ ≫ p ≫ o) hG
  refine ⟨h, e₂, (isPullback_fibreProduct q r).hom_ext ?_ ?_,
    (isPullback_fibreProduct q r).hom_ext ?_ ?_⟩
  · rw [Category.assoc, e₁]
    change _ ≫ _ ≫ L = _
    rw [ι₀_comp_assoc, L₀, ι₁_comp_assoc, K₁, Category.assoc]
  · rw [Category.assoc, e₂, ι₀_fst_assoc, Category.assoc, hs, ← Category.assoc, hf]
  · rw [Category.assoc, e₁]
    change _ ≫ _ ≫ L = _
    rw [ι₁_comp_assoc, L₁, reassoc_of% H₁, Category.assoc, hg₁]
  · rw [Category.assoc, e₂, ι₁_fst_assoc, Category.assoc, hg₂, ht]

end Lifts

namespace ClassicalPrestack

open LanglandsStatement.CentralTwistFixtures (discreteReduction toDiscreteReduction
  ofAlgebraFunctor_reducedPiZero)

variable {k : Type u} [Field k] (Y : ClassicalPrestack k) {W : ClassicalPrestack k}

variable (k) in
/-- The homotopy of the maps of algebras to their reduced quotients. -/
abbrev reductionHomotopy : nerve (CommAlgCat.{u} k) ⊗ Δ[1] ⟶ nerve (CommAlgCat.{u} k) :=
  nerveHomotopy (toDiscreteReduction k)

variable (k) in
theorem ι₁_reductionHomotopy : ι₁ ≫ reductionHomotopy k =
    animatedAlgebras.ofAlgebraFunctor k ≫ animatedAlgebras.reducedPiZero k :=
  (ι₁_nerveHomotopy _).trans (ofAlgebraFunctor_reducedPiZero k).symm

/-- A map `t` from the points to those of the de Rham prestack **restricts to reduced algebras**:
it is the end of a homotopy over the maps of algebras to their reduced quotients. -/
def RestrictsToReduced (t : Y.animatedPoints ⟶ Y.deRham.obj) : Prop :=
  ∃ H : Y.points ⊗ Δ[1] ⟶ Y.points,
    H ≫ Y.pointsProjection = Y.pointsProjection ▷ Δ[1] ≫ reductionHomotopy k ∧ ι₀ ≫ H = 𝟙 _ ∧
      ι₁ ≫ H = t.left ≫
        (fibreProduct Y.pointsProjection (animatedAlgebras.reducedPiZero k)).ι ≫ fst _ _

theorem exists_restrictsToReduced : ∃ t, Y.RestrictsToReduced t := by
  obtain ⟨t, H, h₁, h₂, h₃, h₄⟩ := exists_lift_fibreProduct Y.leftFibrations_pointsProjection
    (θ := reductionHomotopy k) (ι₀_nerveHomotopy _) (ι₁_reductionHomotopy k)
  exact ⟨Over.homMk t h₄, H, h₁, h₂, h₃⟩

variable {Y} in
theorem RestrictsToReduced.areNaturallyEquivalentOver {t : Y.animatedPoints ⟶ Y.deRham.obj}
    (ht : Y.RestrictsToReduced t) {s : W.animatedPoints ⟶ W.deRham.obj}
    (hs : W.RestrictsToReduced s) (F : Y.toBasedCategory ⥤ᵇ W.toBasedCategory) :
    AreNaturallyEquivalentOver W.deRham.proj (animatedPointsMap F ≫ s).left
      (t ≫ (deRhamMap F).hom).left := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨H, hH, H₀, H₁⟩ := ht
  obtain ⟨K, hK, K₀, K₁⟩ := hs
  obtain ⟨h, e, h₀, h₁⟩ := exists_homotopy_fibreProduct W.leftFibrations_pointsProjection
    (pointsMap_pointsProjection F) (ι₁_reductionHomotopy k) hH H₀ H₁ (Over.w t) hK K₀ K₁
    (Over.w s) (g := (deRhamMap F).hom.left)
    ((Subcomplex.lift_ι_assoc _ (range_deRhamMap_le F) (fst _ _)).trans
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (whiskerRight_fst _ _))))
    ((Subcomplex.lift_ι_assoc _ (range_deRhamMap_le F) (snd _ _)).trans
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (whiskerRight_snd _ _))))
  exact areNaturallyEquivalentOver_of_overHomotopy (T := Y.animatedPoints) (Q := W.deRham.obj)
    W.deRham.property h h₀ h₁ e

/-- **The map `Y ⟶ Y_dR`** to the de Rham prestack: it restricts a point over an algebra `R` to the
reduced quotient of `R`. -/
def toDeRham : Y.toPrestack ⟶ Y.deRham :=
  (Y.exists_toPrestackUnit_comp_eq Y.exists_restrictsToReduced.choose).choose

theorem restrictsToReduced_toDeRham : Y.RestrictsToReduced (Y.toPrestackUnit ≫ Y.toDeRham.hom) := by
  rw [toDeRham, (Y.exists_toPrestackUnit_comp_eq _).choose_spec]
  exact Y.exists_restrictsToReduced.choose_spec

variable {Y} in
/-- **The map to the de Rham prestack is natural**, up to a homotopy. -/
theorem areNaturallyEquivalentOver_toDeRham (F : Y.toBasedCategory ⥤ᵇ W.toBasedCategory) :
    AreNaturallyEquivalentOver W.deRham.proj
      (Prestack.Hom.points (toPrestackMap F ≫ W.toDeRham))
      (Prestack.Hom.points (Y.toDeRham ≫ deRhamMap F)) := by
  have := animatedAlgebras.quasicategory k
  refine (Y.isLocalAlong_toPrestackUnit W.deRham.property).areNaturallyEquivalentOver
    W.deRham.property ?_
  have h := Y.restrictsToReduced_toDeRham.areNaturallyEquivalentOver W.restrictsToReduced_toDeRham F
  rw [← Category.assoc, ← toPrestackUnit_naturality, Category.assoc, Category.assoc] at h
  exact h

end ClassicalPrestack

end DerivedGeometry

end
