/-
The dot of a circle at the point.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Kh.TransformMoves
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.PointVariety
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Sheaves.CounitAdjunction
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.PointLikeHom
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.TransformShiftNatural
import Canon.Lemmas.CategoryTheory.Triangulated.LinkedEnds

/-!
# The dot of a circle at the point

A morphism out of the transform of an object by a cap is zero as soon as its adjoint is.  At a
shift `X` of the structure sheaf of the point the composite of the cap and the transform of
`U[-1]{1}` is an extension of `X{2}[-2]` by `X`, so the adjoint of a dot `θ` that is not zero at
the cap lands in the upper end.  Hence the dot of the circle, pushed through the cup, links the
two ends of the bubble, and there are no maps of bidegree twice that of a dot.

## Main results

* `CautisKamnitzer.exists_map_injective_capTransform`
* `CautisKamnitzer.linksEnds_circlePoint`
* `CautisKamnitzer.hom_capTransform_dotShift_dotShift_eq_zero`
-/

open CategoryTheory Limits Pretriangulated AlgebraicGeometry GradedRingDiagram
open DerivedCategory (homologyFunctor singleFunctor)

noncomputable section

/-- A map into an image that is not zero stays so on the third object of a triangle, if there are
none into the image of the first. -/
theorem CategoryTheory.Pretriangulated.comp_map_mor₂_ne_zero {C : Type*} [Category* C]
    [HasZeroObject C] [HasShift C ℤ] [Preadditive C] [∀ k : ℤ, (shiftFunctor C k).Additive]
    [Pretriangulated C] (S : C ⥤ C) [S.IsEquivalence] {A Y B X : C} {f : A ⟶ Y} {g : Y ⟶ B}
    {h : B ⟶ A⟦(1 : ℤ)⟧} (hT : Triangle.mk f g h ∈ distTriang C)
    (h₀ : ∀ u : X ⟶ S.obj A, u = 0) {m : X ⟶ S.obj Y} (hm : m ≠ 0) : m ≫ S.map g ≠ 0 := by
  intro hz
  let e := S.objObjPreimageIso X
  obtain ⟨m', hm'⟩ := S.map_surjective (e.hom ≫ m)
  have hg : m' ≫ g = 0 := S.map_injective <| by
    rw [S.map_comp, hm', Category.assoc, hz, comp_zero, S.map_zero]
  obtain ⟨u, rfl⟩ : ∃ u, m' = u ≫ f := Triangle.coyoneda_exact₂ _ hT m' hg
  refine hm ((cancel_epi e.hom).1 ?_)
  rw [← hm', comp_zero, S.map_comp]
  have hu : e.inv ≫ S.map u = 0 := h₀ _
  rw [show S.map u = 0 from (cancel_epi e.inv).1 (hu.trans comp_zero.symm), zero_comp]

namespace CautisKamnitzer

attribute [local instance] wordOrder

variable (w : Fin 2 → ℤ) {N : ℕ}

/-- The transform of the kernel `U[-1]{1}`. -/
abbrev rightAdjointTransform {n : ℕ} (hn₂ : n + 2 ≤ N) (hn : n ≤ N) (i : Fin (n + 1)) :
    DerivedCategory (chartDiagram hn₂ 2 w).Modules ⥤
      DerivedCategory (chartDiagram hn 2 w).Modules :=
  (fourierMukai (chartDiagram hn₂ 2 w) (chartDiagram hn 2 w)).obj
    (rightAdjointKernel w hn₂ hn i)

/-- The shift `{-2}[2]` of a dot. -/
abbrev dotTwistShift {n : ℕ} (hn : n ≤ N) :
    DerivedCategory (chartDiagram hn 2 w).Modules ⥤ DerivedCategory (chartDiagram hn 2 w).Modules :=
  (chartDiagram hn 2 w).derivedTwist (-2) ⋙
    shiftFunctor (DerivedCategory (chartDiagram hn 2 w).Modules) (2 : ℤ)

/-- The shift of a dot is that by a shift and a twist. -/
def dotTwistShiftIso {n : ℕ} (hn : n ≤ N) :
    (chartDiagram hn 2 w).shiftTwist 2 (-2) ≅ dotTwistShift w hn :=
  ((chartDiagram hn 2 w).derivedTwist (-2)).commShiftIso (2 : ℤ)

instance {n : ℕ} (hn : n ≤ N) : (dotTwistShift w hn).IsEquivalence :=
  Functor.isEquivalence_of_iso (dotTwistShiftIso w hn)

/-- The shift of a dot keeps bounded coherent objects. -/
theorem isBoundedCoherent_dotTwistShift {n : ℕ} (hn : n ≤ N)
    {A : DerivedCategory (chartDiagram hn 2 w).Modules} (hA : isBoundedCoherent _ A) :
    isBoundedCoherent _ ((dotTwistShift w hn).obj A) :=
  isBoundedCoherent_shift (isBoundedCoherent_derivedTwist hA _) _

section General

variable {n : ℕ} (hn : n ≤ N) (hn₂ : n + 2 ≤ N) (i : Fin (n + 1))

/-- **A map out of the transform by a cap is zero if its adjoint is.** -/
theorem exists_map_injective_capTransform {A : DerivedCategory (chartDiagram hn 2 w).Modules}
    (hA : isBoundedCoherent _ A) :
    ∃ η : A ⟶ (rightAdjointTransform w hn₂ hn i).obj ((capTransform w hn hn₂ i).obj A),
      ∀ B, isBoundedCoherent _ B → ∀ f : (capTransform w hn hn₂ i).obj A ⟶ B,
        η ≫ (rightAdjointTransform w hn₂ hn i).map f = 0 → f = 0 := by
  obtain ⟨β, γ, h, hC⟩ := exists_distTriang_counitCone w hn₂ hn i
  obtain ⟨adj, -⟩ := exists_adjunction_counit w hn₂ hn i hC
  let F := boundedCoherentRestrict (capTransform w hn hn₂ i)
    (isBoundedCoherent_fourierMukai_capKernel w hn₂ hn i)
  let R := boundedCoherentRestrict (rightAdjointTransform w hn₂ hn i)
    (isBoundedCoherent_fourierMukai_of_kernel w hn₂ hn
      (isBoundedCoherent_rightAdjointKernel w hn₂ hn i))
  let A' : BoundedCoherentDerived (chartDiagram hn 2 w) := ⟨A, hA⟩
  refine ⟨(adj.unit.app A').hom, fun B hB f hf => ?_⟩
  let B' : BoundedCoherentDerived (chartDiagram hn₂ 2 w) := ⟨B, hB⟩
  let f' : F.obj A' ⟶ B' := (isBoundedCoherent _).homMk f
  have h0 : adj.homEquiv A' B' f' = adj.homEquiv A' B' 0 := by
    rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
    refine ObjectProperty.hom_ext _ (hf.trans ?_)
    show (0 : A ⟶ _) = (adj.unit.app A').hom ≫ (rightAdjointTransform w hn₂ hn i).map 0
    rw [Functor.map_zero, comp_zero]
  exact congrArg (fun φ => φ.hom) ((adj.homEquiv A' B').injective h0)

/-- **The triangle `A ⟶ R C A ⟶ A{2}[-2]`** of the cap and the transform of `U[-1]{1}`. -/
theorem exists_distTriang_rightAdjointTransform
    {A : DerivedCategory (chartDiagram hn 2 w).Modules} (hA : isBoundedCoherent _ A) :
    ∃ (η : A ⟶ (rightAdjointTransform w hn₂ hn i).obj ((capTransform w hn hn₂ i).obj A))
      (g : (rightAdjointTransform w hn₂ hn i).obj ((capTransform w hn hn₂ i).obj A) ⟶
        ((chartDiagram hn 2 w).shiftTwist (-2) 2).obj A)
      (δ : ((chartDiagram hn 2 w).shiftTwist (-2) 2).obj A ⟶ A⟦(1 : ℤ)⟧),
      Triangle.mk η g δ ∈ distTriang _ := by
  obtain ⟨η, g, δ, hT⟩ := exists_distTriang_rightAdjointKernel w hn₂ hn i
  obtain ⟨δ', hδ⟩ := exists_distTriang_fourierMukai_app A hT
  let u := (fourierMukaiDiagonalSheafIso hn 2 w).app ⟨A, hA⟩
  exact exists_distTriang_of_isos hδ u.symm
    ((fourierMukaiConvolutionObjIso (chartDiagram hn 2 w) (chartDiagram hn₂ 2 w)
      (chartDiagram hn 2 w) _ _).app A).symm
    ((shiftTwist _ (-2) 2).mapIso u.symm ≪≫ (fourierMukaiShiftTwistAppIso _ _ _ (-2) 2 A).symm)

end General

section Point

variable (h₂ : 0 + 2 ≤ N) (s t : ℤ)

/-- A shift and a twist of the structure sheaf of the point. -/
abbrev pointObject (N : ℕ) (s t : ℤ) :
    DerivedCategory (chartDiagram (Nat.zero_le N) 2 w).Modules :=
  (shiftTwist _ s t).obj (unitObject (chartDiagram (Nat.zero_le N) 2 w))

/-- There are no maps from a shift of the point to its shifts of dots. -/
theorem hom_pointObject_dotShift_eq_zero
    (u : pointObject w N s t ⟶ (dotTwistShift w (Nat.zero_le N)).obj (pointObject w N s t)) :
    u = 0 :=
  hom_shiftTwist_unit_eq_zero (isZero_homology_twist_shift (-2) 2 (-s) (2 + -s) rfl
    (isZero_homology_shiftTwist_unit (by omega))) u

/-- **The adjoint of a nonzero dot is invertible into the upper end.** -/
theorem exists_isIso_adjoint_dot
    {θ : 𝟭 (DerivedCategory (chartDiagram h₂ 2 w).Modules) ⟶ dotTwistShift w h₂}
    (hθ : θ.app ((capTransform w (Nat.zero_le N) h₂ 0).obj (pointObject w N s t)) ≠ 0) :
    LinksEnds (dotTwistShift w (Nat.zero_le N))
      ((rightAdjointTransform w h₂ (Nat.zero_le N) 0).mapArrow.obj
        (Arrow.mk (θ.app ((capTransform w (Nat.zero_le N) h₂ 0).obj (pointObject w N s t)))))
      (pointObject w N s t)
      ((shiftTwist _ (-2) 2).obj (pointObject w N s t)) := by
  let h₀ := Nat.zero_le N
  let X := pointObject w N s t
  let S := dotTwistShift w h₀
  let R := rightAdjointTransform w h₂ h₀ 0
  let A := (capTransform w h₀ h₂ 0).obj X
  have hX : isBoundedCoherent _ X := isBoundedCoherent_shiftTwist_unit w s t
  have hA : isBoundedCoherent _ A := isBoundedCoherent_capTransform w h₀ h₂ 0 hX
  obtain ⟨η, hη⟩ := exists_map_injective_capTransform w h₀ h₂ 0 hX
  obtain ⟨η₀, g, δ, hT⟩ := exists_distTriang_rightAdjointTransform w h₀ h₂ 0 hX
  obtain ⟨v, hv⟩ : ∃ v, η = v ≫ η₀ := Triangle.coyoneda_exact₂ _ hT η
    (hom_shiftTwist_unit_eq_zero (isZero_homology_shiftTwist (i := -2 + -s) rfl
      (isZero_homology_shiftTwist_unit (by omega))) _)
  let e : R.obj ((dotTwistShift w h₂).obj A) ≅ S.obj (R.obj A) :=
    ((fourierMukaiObjectTwistShiftIso 2 (-2) (chartDiagram h₂ 2 w) (chartDiagram h₀ 2 w)).app
      (rightAdjointKernel w h₂ h₀ 0)).app A
  refine ⟨η₀, g, δ, e, hT, ?_⟩
  have hne : η₀ ≫ R.map (θ.app A) ≫ e.hom ≠ 0 := fun h => hθ <|
    hη _ (isBoundedCoherent_dotTwistShift w h₂ hA) _ <| by
      rw [← cancel_mono e.hom, zero_comp, Category.assoc, hv, Category.assoc, h, comp_zero]
  have hz : (η₀ ≫ R.map (θ.app A) ≫ e.hom) ≫ S.map g ≠ 0 :=
    comp_map_mor₂_ne_zero S hT (hom_pointObject_dotShift_eq_zero w s t) hne
  let back : S.obj ((shiftTwist _ (-2) 2).obj X) ≅ X :=
    ((dotTwistShiftIso w h₀).symm.app _) ≪≫
      (shiftTwistAddIso _ (show (-2 : ℤ) + 2 = 0 by omega)
        (show (2 : ℤ) + -2 = 0 by omega)).app X ≪≫
      (shiftTwistZeroIso _).app X
  let φ := η₀ ≫ R.map (θ.app A) ≫ e.hom ≫ S.map g
  have hφ : φ ≫ back.hom ≠ 0 := fun h => hz <| by
    rw [← cancel_mono back.hom, zero_comp]
    simpa [φ, Category.assoc] using h
  have := isIso_end_shiftTwist (X := chartDiagram h₀ 2 w) (Iso.refl X) isIso_end_unitObject _ hφ
  have h' : IsIso ((φ ≫ back.hom) ≫ back.inv) := inferInstance
  rw [Category.assoc, back.hom_inv_id, Category.comp_id] at h'
  exact h'

/-- **The dot of a circle at the point links the ends of the bubble.** -/
theorem linksEnds_circlePoint
    {θ : 𝟭 (DerivedCategory (chartDiagram h₂ 2 w).Modules) ⟶ dotTwistShift w h₂}
    (hθ : θ.app ((capTransform w (Nat.zero_le N) h₂ 0).obj (pointObject w N s t)) ≠ 0) :
    LinksEnds (dotTwistShift w (Nat.zero_le N))
      ((cupTransform w h₂ (Nat.zero_le N) 0).mapArrow.obj
        (Arrow.mk (θ.app ((capTransform w (Nat.zero_le N) h₂ 0).obj (pointObject w N s t)))))
      ((shiftTwist _ 1 (-1)).obj (pointObject w N s t))
      ((shiftTwist _ (-1) 1).obj (pointObject w N s t)) := by
  let h₀ := Nat.zero_le N
  let X := pointObject w N s t
  let Δ := (singleFunctor ((chartDiagram h₀ 2 w).prod (chartDiagram h₀ 2 w)).Modules 0).obj
    (diagonalSheaf h₀ 2 w)
  let K := (shiftTwist _ 1 (-1)).obj Δ
  let G := (fourierMukai (chartDiagram h₀ 2 w) (chartDiagram h₀ 2 w)).obj K
  have hX : isBoundedCoherent _ X := isBoundedCoherent_shiftTwist_unit w s t
  obtain ⟨l⟩ := nonempty_kernelComp_diagonalSheaf_left h₀ 2 w (rightAdjointKernel w h₂ h₀ 0)
    (isBoundedCoherent_rightAdjointKernel w h₂ h₀ 0)
  let k : kernelComp K (rightAdjointKernel w h₂ h₀ 0) ≅ cupKernel w h₂ h₀ 0 :=
    kernelShiftTwistLeftIso h₂ h₀ h₀ 2 w 1 (-1) Δ (rightAdjointKernel w h₂ h₀ 0) ≪≫
      (shiftTwist _ 1 (-1)).mapIso l ≪≫
      (shiftTwistAddIso _ (show (-1 : ℤ) + 1 = 0 by omega)
        (show (1 : ℤ) + -1 = 0 by omega)).app _ ≪≫
      (shiftTwistZeroIso _).app _
  let U : rightAdjointTransform w h₂ h₀ 0 ⋙ G ≅ cupTransform w h₂ h₀ 0 :=
    (fourierMukaiConvolutionObjIso (chartDiagram h₂ 2 w) (chartDiagram h₀ 2 w)
      (chartDiagram h₀ 2 w) K (rightAdjointKernel w h₂ h₀ 0)).symm ≪≫ (fourierMukai _ _).mapIso k
  let γ : dotTwistShift w h₀ ⋙ G ≅ G ⋙ dotTwistShift w h₀ :=
    (fourierMukaiObjectTwistShiftIso 2 (-2) (chartDiagram h₀ 2 w) (chartDiagram h₀ 2 w)).app K
  have hG (Y) (hY : isBoundedCoherent _ Y) :
      Nonempty (G.obj Y ≅ (shiftTwist _ 1 (-1)).obj Y) :=
    ⟨fourierMukaiShiftTwistAppIso _ _ _ 1 (-1) Y ≪≫
      (shiftTwist _ 1 (-1)).mapIso ((fourierMukaiDiagonalSheafIso h₀ 2 w).app ⟨Y, hY⟩)⟩
  obtain ⟨a⟩ := hG X hX
  obtain ⟨b⟩ := hG ((shiftTwist _ (-2) 2).obj X)
    (isBoundedCoherent_derivedTwist (isBoundedCoherent_shift hX _) _)
  refine (((exists_isIso_adjoint_dot w h₂ s t hθ).map G γ).of_iso ?_).of_ends a
    (b ≪≫ (shiftTwistAddIso _ (show (-2 : ℤ) + 1 = -1 by omega)
      (show (2 : ℤ) + -1 = 1 by omega)).app X)
  exact ((Functor.mapArrowFunctor _ _).mapIso U).app
    (Arrow.mk (θ.app ((capTransform w h₀ h₂ 0).obj X)))

/-- **There are no maps of bidegree twice that of a dot at the cap of a shift of the point.** -/
theorem hom_capTransform_dotShift_dotShift_eq_zero
    (f : (capTransform w (Nat.zero_le N) h₂ 0).obj (pointObject w N s t) ⟶
      (dotTwistShift w h₂).obj ((dotTwistShift w h₂).obj
        ((capTransform w (Nat.zero_le N) h₂ 0).obj (pointObject w N s t)))) : f = 0 := by
  let h₀ := Nat.zero_le N
  let X := pointObject w N s t
  let R := rightAdjointTransform w h₂ h₀ 0
  let A := (capTransform w h₀ h₂ 0).obj X
  have hX : isBoundedCoherent _ X := isBoundedCoherent_shiftTwist_unit w s t
  have hA : isBoundedCoherent _ A := isBoundedCoherent_capTransform w h₀ h₂ 0 hX
  obtain ⟨η, hη⟩ := exists_map_injective_capTransform w h₀ h₂ 0 hX
  obtain ⟨η₀, g, δ, hT⟩ := exists_distTriang_rightAdjointTransform w h₀ h₂ 0 hX
  refine hη _ (isBoundedCoherent_dotTwistShift w h₂ (isBoundedCoherent_dotTwistShift w h₂ hA)) f
    (hom_shiftTwist_unit_eq_zero ?_ _)
  let γ := (fourierMukaiObjectTwistShiftIso 2 (-2) (chartDiagram h₂ 2 w) (chartDiagram h₀ 2 w)).app
    (rightAdjointKernel w h₂ h₀ 0)
  let e : R.obj ((dotTwistShift w h₂).obj ((dotTwistShift w h₂).obj A)) ≅
      (dotTwistShift w h₀).obj ((dotTwistShift w h₀).obj (R.obj A)) :=
    γ.app _ ≪≫ (dotTwistShift w h₀).mapIso (γ.app A)
  refine IsZero.of_iso ?_ ((homologyFunctor _ (-s)).mapIso e)
  refine isZero_homology_twist_shift (-2) 2 (-s) (2 + -s) rfl
    (isZero_homology_twist_shift (-2) 2 (2 + -s) (4 + -s) (by omega) ?_)
  exact ShortComplex.Exact.isZero_of_both_zeros
    (DerivedCategory.HomologySequence.exact₂ _ hT (4 + -s))
    ((isZero_homology_shiftTwist_unit (by omega)).eq_of_src _ _)
    ((isZero_homology_shiftTwist (i := -2 + (4 + -s)) rfl
      (isZero_homology_shiftTwist_unit (by omega))).eq_of_tgt _ _)

end Point

end CautisKamnitzer

end
