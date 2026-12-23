/-
Naturality of the map to the de Rham prestack.
-/
import Canon.Lemmas.DerivedGeometry.BaseChange.PathSquare
import Canon.Lemmas.DerivedGeometry.DG.ModuleFamilySegal
import Canon.Lemmas.DerivedGeometry.PullbackHomotopyInvertible
import Canon.Lemmas.DerivedGeometry.ToDeRham
import Canon.Lemmas.InfinityCat.CoCartesianSectionsUniversal
import Canon.Lemmas.InfinityCat.CompactObjects.EventuallyTrivial
import Canon.Lemmas.InfinityCat.LeftAnodyneHomotopy

/-!
# The map to the de Rham prestack is natural

The map of a prestack to its de Rham prestack is given by lifts along a homotopy, and such lifts
are unique up to homotopy, so it is natural up to homotopy.  On sheaves: the quasi-coherent sheaf
that underlies the pullback of a D-module is the pullback of the one that underlies the D-module.

## Main results

* `DerivedGeometry.Prestack.exists_homotopy_comp_toDeRham`: the homotopy.
* `DerivedGeometry.Prestack.exists_toDeRham_pullback`: underlying sheaves of pullbacks.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] {X Y : Prestack k} (f : X ⟶ Y)

/-- The maps to de Rham prestacks that are given by lifts along one homotopy commute with every map
of prestacks, up to a homotopy over the algebras. -/
theorem exists_homotopy_comp_toDeRham {θ : animatedAlgebras k ⊗ Δ[1] ⟶ animatedAlgebras k}
    (hθ : ι₁ ≫ θ = animatedAlgebras.reducedPoints k) {p : X ⟶ deRham X} {q : Y ⟶ deRham Y}
    {P : X.points ⊗ Δ[1] ⟶ X.points} (hP : P ≫ X.proj = X.proj ▷ Δ[1] ≫ θ) (P₀ : ι₀ ≫ P = 𝟙 _)
    (P₁ : ι₁ ≫ P = Hom.points p ≫
      (DerivedGeometry.fibreProduct X.proj (animatedAlgebras.reducedPoints k)).ι ≫ fst _ _)
    {Q : Y.points ⊗ Δ[1] ⟶ Y.points} (hQ : Q ≫ Y.proj = Y.proj ▷ Δ[1] ≫ θ) (Q₀ : ι₀ ≫ Q = 𝟙 _)
    (Q₁ : ι₁ ≫ Q = Hom.points q ≫
      (DerivedGeometry.fibreProduct Y.proj (animatedAlgebras.reducedPoints k)).ι ≫ fst _ _) :
    ∃ h : X.points ⊗ Δ[1] ⟶ (deRham Y).points, h ≫ (deRham Y).proj = fst _ _ ≫ X.proj ∧
      ι₀ ≫ h = Hom.points (f ≫ q) ∧ ι₁ ≫ h = Hom.points (p ≫ deRhamMap f) := by
  have e : Hom.points f ▷ Δ[1] ≫ Q ≫ Y.proj = P ≫ Hom.points f ≫ Y.proj := by
    rw [hQ, ← comp_whiskerRight_assoc, Hom.points_proj, hP]
  have : Mono (ι₀ : X.points ⟶ X.points ⊗ Δ[1]) := mono_of_mono_fac (ι₀_fst _)
  obtain ⟨L, L₀, L₁, hL, -⟩ := leftFibrations.exists_homotopy_of_leftAnodyne Y.property ι₀
    (InfinityCat.leftAnodyne_ι₀ X.points) (Hom.points f ▷ Δ[1] ≫ Q) (P ≫ Hom.points f)
    (by rw [ι₀_comp_assoc, Q₀, Category.comp_id, reassoc_of% P₀])
    (by simpa only [Category.assoc] using e)
  let G := ι₁ ▷ Δ[1] ≫ L
  have hG : G ≫ Y.proj = (fst _ _ ≫ X.proj) ≫ animatedAlgebras.reducedPoints k := by
    change (_ ≫ L) ≫ Y.proj = _
    rw [Category.assoc, hL, whiskerRight_fst_assoc, Category.assoc, ι₁_comp_assoc, hQ,
      ι₁_comp_assoc, hθ, ← Category.assoc (Hom.points f), Hom.points_proj, Category.assoc]
  obtain ⟨h, h₁, h₂⟩ := (isPullback_fibreProduct Y.proj
    (animatedAlgebras.reducedPoints k)).exists_lift G (fst _ _ ≫ X.proj) hG
  have key : ∀ {e : X.points ⟶ X.points ⊗ Δ[1]} (_ : e ≫ fst _ _ = 𝟙 _) (g : X ⟶ deRham Y),
      e ≫ G = Hom.points g ≫
        (DerivedGeometry.fibreProduct Y.proj (animatedAlgebras.reducedPoints k)).ι ≫ fst _ _ →
      e ≫ h = Hom.points g := fun {e} he g hg => by
    refine (isPullback_fibreProduct Y.proj (animatedAlgebras.reducedPoints k)).hom_ext ?_ ?_
    · exact (Category.assoc _ _ _).trans ((congrArg (e ≫ ·) h₁).trans
          (hg.trans (Category.assoc _ _ _).symm))
    · rw [Category.assoc, h₂, reassoc_of% he]
      exact (Hom.points_proj g).symm
  refine ⟨h, h₂, key (ι₀_fst _) _ ?_, key (ι₁_fst _) _ ?_⟩
  · change _ ≫ _ ≫ L = (Hom.points f ≫ Hom.points q) ≫ _
    rw [ι₀_comp_assoc, L₀, ι₁_comp_assoc, Q₁, Category.assoc]
  · change _ ≫ _ ≫ L = (Hom.points p ≫ Hom.points (deRhamMap f)) ≫ _
    rw [ι₁_comp_assoc, L₁, reassoc_of% P₁, Category.assoc]
    refine congrArg (Hom.points p ≫ ·) ?_
    refine ((Subcomplex.lift_ι_assoc _ (range_deRhamMap_le f) (fst _ _)).trans ?_).symm
    exact (Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (whiskerRight_fst _ _)).trans (Category.assoc _ _ _).symm)

/-- A natural map to the de Rham prestack exists along each natural map of animated algebras to
their reduced algebras of components. -/
theorem exists_toDeRham_lift (Y : Prestack k)
    {θ : animatedAlgebras k ⊗ Δ[1] ⟶ animatedAlgebras k} (hθ₀ : ι₀ ≫ θ = 𝟙 _)
    (hθ₁ : ι₁ ≫ θ = animatedAlgebras.reducedPoints k) :
    ∃ (q : Y ⟶ deRham Y) (Q : Y.points ⊗ Δ[1] ⟶ Y.points), Q ≫ Y.proj = Y.proj ▷ Δ[1] ≫ θ ∧
      ι₀ ≫ Q = 𝟙 _ ∧ ι₁ ≫ Q = Hom.points q ≫
        (DerivedGeometry.fibreProduct Y.proj (animatedAlgebras.reducedPoints k)).ι ≫ fst _ _ := by
  obtain ⟨Q, hQ, Q₀⟩ := leftFibrations.exists_homotopy_lift₀ Y.property (Y.proj ▷ Δ[1] ≫ θ) (𝟙 _)
    (by rw [ι₀_comp_assoc, hθ₀, Category.id_comp, Category.comp_id])
  obtain ⟨q, hq, hq'⟩ := (isPullback_fibreProduct Y.proj
    (animatedAlgebras.reducedPoints k)).exists_lift (ι₁ ≫ Q) Y.proj (by
      rw [Category.assoc, hQ, ι₁_comp_assoc, hθ₁])
  exact ⟨ObjectProperty.homMk (Over.homMk q hq'), Q, hQ, Q₀, hq.symm⟩

/-- **The quasi-coherent sheaf under the pullback of a D-module** is the pullback of the one under
the D-module. -/
theorem exists_toDeRham_pullback [Algebra ℚ k] :
    ∃ (p : X ⟶ deRham X) (q : Y ⟶ deRham Y), IsToDeRham p ∧ IsToDeRham q ∧
      AreNaturallyEquivalent (underlyingPullback q ≫ underlyingPullback f)
        (underlyingPullback (deRhamMap f) ≫ underlyingPullback p) := by
  have := quasicategory_dgAlgebra k
  obtain ⟨θ, hθ⟩ := animatedAlgebras.exists_isReductionTransformation k
  obtain ⟨p, P, hP, P₀, P₁⟩ := exists_toDeRham_lift X hθ.1 hθ.2.1
  obtain ⟨q, Q, hQ, Q₀, Q₁⟩ := exists_toDeRham_lift Y hθ.1 hθ.2.1
  obtain ⟨h, hh, h₀, h₁⟩ := exists_homotopy_comp_toDeRham f hθ.2.1 hP P₀ P₁ hQ Q₀ Q₁
  refine ⟨p, q, ⟨θ, hθ, P, hP, P₀, P₁⟩, ⟨θ, hθ, Q, hQ, Q₀, Q₁⟩, ?_⟩
  rw [← underlyingPullback_comp, ← underlyingPullback_comp]
  exact ⟨pullbackHomotopy h hh, lift_const_pullbackHomotopy _ h hh _ h₀,
    lift_const_pullbackHomotopy _ h hh _ h₁,
    isInvertibleTransformation_pullbackHomotopy (isCoCartesianFamily_moduleFamilyProj k) h hh⟩

end DerivedGeometry.Prestack

end
