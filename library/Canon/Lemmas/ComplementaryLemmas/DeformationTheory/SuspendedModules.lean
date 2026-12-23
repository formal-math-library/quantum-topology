import Canon.Lemmas.ComplementaryLemmas.DeformationTheory.CotangentSpaces
import Canon.Lemmas.DerivedGeometry.Cotangent.ModuleCofibres
import Canon.Lemmas.DerivedGeometry.PointZeroRing
import Canon.Lemmas.InfinityCat.Stable.CofiberFunctor

/-!
# Suspensions of modules, and the deformation theory of the point

Connective modules over an animated algebra have cofibres, so they have suspension functors `M[n]`
for every `n`.  The cotangent spaces of the point are zero, so the point has a corepresentable
`(-n)`-connective deformation theory for every `n`.

## Main results

* `ComplementaryLemmas.DeformationTheory.exists_isIteratedSuspension`: the functors `M[n]`.
* `ComplementaryLemmas.DeformationTheory.hasCorepresentableDeformationTheory_point`
-/

universe u

open CategoryTheory Limits SSet Simplicial MonoidalCategory InfinityCat DerivedGeometry

noncomputable section

namespace ComplementaryLemmas.DeformationTheory

/-! ### Suspension functors -/

/-- A pointed quasicategory with cofibres has a suspension functor. -/
theorem exists_section_of_cofibres {C : SSet.{u}} [Quasicategory C] (h₀ : ∃ c, IsZeroVertex C c)
    (h : ∀ {x y : C _⦋0⦌} (g : Edge x y), Nonempty g.Cofiber) :
    ∃ s : C ⟶ (suspensionDiagrams C : SSet.{u}),
      s ≫ (suspensionDiagrams C).ι ≫ evalAt C (unitSquareVertex 0 0) = 𝟙 C := by
  refine (exists_section_of_hasLiftingProperty_boundary _
    (hasLiftingProperty_boundary_of_isInitialOver isInitialOver_suspensionFirstCorner
      (exists_suspensionSquare_of_cofibres h₀ fun g => ?_))).imp fun _ h => h.1
  obtain ⟨F⟩ := h g
  obtain ⟨z, h₁, h₂⟩ := exists_square_map F.τ₁ F.τ₂
  obtain ⟨-, hv, hiff⟩ := NerveSquare.isPushoutSquare_congr
    (τ₁ := (unitSquareTriangle 0 1).map z) (τ₂ := (unitSquareTriangle 1 0).map z) h₁ h₂
  refine ⟨z, ?_, hv.symm ▸ F.isCofiberSequence.1, hiff.2 F.isCofiberSequence.2⟩
  rw [← F.τ₂.d₂, ← h₂]
  exact ((unitSquareTriangle 1 0).map z).d₂.symm

/-- A pointed quasicategory with cofibres has iterated suspension functors. -/
theorem exists_isIteratedSuspension_of_cofibres {C : SSet.{u + 1}} [Quasicategory C]
    (h₀ : ∃ c, IsZeroVertex C c) (h : ∀ {x y : C _⦋0⦌} (g : Edge x y), Nonempty g.Cofiber)
    (n : ℕ) : ∃ S : C ⟶ C, IsIteratedSuspension C n S := by
  obtain ⟨s, hs⟩ := exists_section_of_cofibres h₀ h
  induction n with
  | zero => exact ⟨𝟙 C, rfl⟩
  | succ n ih =>
    obtain ⟨S, hS⟩ := ih
    exact ⟨_, S, s, hS, hs, rfl⟩

variable {k : Type u} [CommRing k]

/-- **Connective modules over an animated algebra have iterated suspension functors.** -/
theorem exists_isIteratedSuspension (B : (animatedAlgebras k) _⦋0⦌) (n : ℕ) :
    ∃ S, IsIteratedSuspension (modulesOver B : SSet.{u + 1}) n S := by
  have := Cotangent.innerFibration_toAlgebra (k := k)
  have := Cotangent.quasicategory_animatedAlgebras k
  have := Cotangent.quasicategory_modulesOver B
  exact exists_isIteratedSuspension_of_cofibres ⟨_, Cotangent.isZeroVertex_zeroObject B⟩
    Cotangent.nonempty_cofiber n

/-! ### The point -/

/-- A functor with contractible values is corepresented by the zero object, and so are its
desuspensions. -/
theorem isDesuspension_of_isIso {C : SSet.{u + 1}} {n : ℕ} {S : C ⟶ C}
    (hS : IsIteratedSuspension C n S) {c : C _⦋0⦌} (hc : IsStronglyInitial c) (W : Over C)
    [IsIso W.hom] : IsDesuspension IsCorepresentable n W := by
  have hV : leftFibrations (𝟙 C) := MorphismProperty.rlp_of_isIso _ (𝟙 C)
  have : InnerFibration (pullback.snd (𝟙 C) S) :=
    leftFibrations.innerFibration (MorphismProperty.rlp_of_isIso _ _)
  have : InnerFibration W.hom := leftFibrations.innerFibration (MorphismProperty.rlp_of_isIso _ _)
  let e : W.left ⟶ pullback (𝟙 C) S := pullback.lift (W.hom ≫ S) W.hom (Category.comp_id _)
  have he : e ≫ pullback.snd (𝟙 C) S = W.hom := pullback.lift_snd _ _ _
  have h₀ : e ≫ pullback.snd (𝟙 C) S ≫ inv W.hom = 𝟙 _ := by rw [reassoc_of% he, IsIso.hom_inv_id]
  have h₁ : (pullback.snd (𝟙 C) S ≫ inv W.hom) ≫ e = 𝟙 _ :=
    (cancel_mono (pullback.snd (𝟙 C) S)).1 (by simp [he])
  have key : IsEquivalenceOver W.hom (pullback.snd (𝟙 C) S) e :=
    ⟨he, pullback.snd (𝟙 C) S ≫ inv W.hom, by simp,
      h₀ ▸ CatTransfer.areNaturallyEquivalentOver_rfl _,
      h₁ ▸ CatTransfer.areNaturallyEquivalentOver_rfl _⟩
  exact ⟨S, hS, Over.mk (𝟙 C), hV, ⟨c, hc⟩, e, key⟩

/-- The deformations of a point of the point are those of modules. -/
theorem isIso_module_point (y : (Prestack.point k).points _⦋0⦌) :
    IsIso (deformationsAt.module (Prestack.point k) y) := by
  have : IsIso (Prestack.point k).proj := inferInstanceAs (IsIso (𝟙 (animatedAlgebras k)))
  have : IsIso (deformations.pair (Prestack.point k)) := inferInstanceAs (IsIso (pullback.snd _ _))
  let i := (InfinityCat.fibre (animatedModules.toAlgebra k) ((Prestack.point k).proj.app _ y)).ι
  let j := (InfinityCat.fibre (deformations.point (Prestack.point k)) y).ι
  have hj : deformationsAt.module (Prestack.point k) y ≫ i =
    j ≫ deformations.pair (Prestack.point k) := Subcomplex.lift_ι _ _
  have hi : (i ≫ inv (deformations.pair (Prestack.point k))) ≫
      deformations.point (Prestack.point k) = SSet.const y := by
    have h := deformations.point_proj (Prestack.point k)
    rw [← cancel_mono (Prestack.point k).proj, Category.assoc, Category.assoc, h,
      IsIso.inv_hom_id_assoc, fibre_ι_comp, SSet.const_comp]
  refine ⟨Subcomplex.lift _ (range_le_fibre _ _ _ hi), ?_, ?_⟩
  · rw [← cancel_mono j, Category.assoc, Subcomplex.lift_ι, reassoc_of% hj, IsIso.hom_inv_id,
      Category.comp_id, Category.id_comp]
  · rw [← cancel_mono i, Category.assoc, hj, Subcomplex.lift_ι_assoc, Category.assoc,
      IsIso.inv_hom_id, Category.comp_id, Category.id_comp]

/-- **The point has a corepresentable deformation theory** with every bound: its cotangent spaces
are zero. -/
theorem hasCorepresentableDeformationTheory_point (n : ℕ) :
    HasCorepresentableDeformationTheory (Prestack.point k) n := by
  refine ⟨fun _ _ => Prestack.isLocalAlong_pointObj _, ⟨fun y => ?_, fun _ _ =>
    Prestack.isLocalAlong_pointObj _⟩, fun _ _ => Prestack.isLocalAlong_pointObj _⟩
  have := Cotangent.innerFibration_toAlgebra (k := k)
  have := Cotangent.quasicategory_animatedAlgebras k
  have := Cotangent.quasicategory_modulesOver ((Prestack.point k).proj.app _ y)
  obtain ⟨S, hS⟩ := exists_isIteratedSuspension ((Prestack.point k).proj.app _ y) n
  have : IsIso (Over.mk (deformationsAt.module (Prestack.point k) y)).hom := isIso_module_point y
  exact isDesuspension_of_isIso hS
    (isStronglyInitial_of_isHomInitial (Cotangent.isZeroVertex_zeroObject _).1) _

end ComplementaryLemmas.DeformationTheory

end
