import Canon.Lemmas.ClassicalLanglands.SixOperations.Proper.PointComparison

/-!
# Immersions on objects supported in a closed image

On the objects supported in a closed set whose image under an immersion stays closed, `f_!` and
`f_*` are isomorphic: for an open immersion both are determined by excision, and an immersion is
a closed immersion followed by an open one.

## Main results

* `ClassicalLanglands.ProperComparison.Operations.vanishesOn_of_le_iSup`
* `ClassicalLanglands.ProperComparison.Operations.nonempty_bangIsoPush_of_isImmersion`
-/

universe u v w

open CategoryTheory Limits Pretriangulated AlgebraicGeometry TopologicalSpace

noncomputable section

namespace ClassicalLanglands.ProperComparison.Operations

variable {k : Type u} [Field k] {H : SmoothVariety k → Type v} [∀ X, Category.{w} (H X)]
  [∀ X, HasShift (H X) ℤ] [∀ X, HasZeroObject (H X)] [∀ X, Preadditive (H X)]
  [∀ X (n : ℤ), (shiftFunctor (H X) n).Additive] [∀ X, Pretriangulated (H X)] (O : Operations H)
  {X Y : SmoothVariety k}

/-- An object vanishing on opens vanishes on the opens they cover. -/
theorem vanishesOn_of_le_iSup {ι : Type*} {U : ι → X.obj.left.Opens} {V : X.obj.left.Opens}
    (h : ∀ p ∈ V, ∃ i, p ∈ U i) {M : H X} (hM : ∀ i, O.vanishesOn X (U i) M) :
    O.vanishesOn X V M :=
  O.isZero_of_cover (fun i => toSchemeHom (openInclusion X V) ⁻¹ᵁ U i)
    (fun p => h p.1 p.2) fun i => O.vanishesOn_pull _ (hM i)

theorem vanishesOn_bang (f : X ⟶ Y) {W : Y.obj.left.Opens} {M : H X}
    (hM : O.vanishesOn X (toSchemeHom f ⁻¹ᵁ W) M) : O.vanishesOn Y W ((O.bang f).obj M) :=
  ((O.bang _).map_isZero hM).of_iso ((O.nonempty_bang_pull f W).some.app M)

/-- An open immersion with objects supported in a set closed in the target: `j_! ≅ j_*`. -/
theorem nonempty_bangIsoPush_openInclusion (P : SmoothVariety k) (V W : P.obj.left.Opens)
    (h : ∀ p, p ∈ W ∨ p ∈ V) :
    Nonempty ((O.vanishesOn (restrictOpen P V) (toSchemeHom (openInclusion P V) ⁻¹ᵁ W)).ι ⋙
        O.bang (openInclusion P V) ≅
      (O.vanishesOn (restrictOpen P V) (toSchemeHom (openInclusion P V) ⁻¹ᵁ W)).ι ⋙
        O.push (openInclusion P V)) := by
  let j := openInclusion P V
  have := O.isIso_openAdj_counit j
  let e : O.bang j ⋙ O.pull j ≅ 𝟭 _ :=
    ((((O.bangAdj j).comp (O.openAdj j)).ofNatIsoRight
      (asIso (O.openAdj j).counit))).leftAdjointUniq Adjunction.id
  let ι' := (O.vanishesOn (restrictOpen P V) (toSchemeHom j ⁻¹ᵁ W)).ι
  let η : ι' ⋙ O.bang j ⟶ ι' ⋙ O.bang j ⋙ O.pull j ⋙ O.push j :=
    Functor.whiskerLeft ι' (Functor.whiskerLeft (O.bang j) (O.openAdj j).unit)
  have : ∀ A, IsIso (η.app A) := fun A =>
    O.isIso_unit_app_of_vanishesOn h (O.vanishesOn_bang j A.property)
  have : IsIso η := NatIso.isIso_of_isIso_app η
  exact ⟨asIso η ≪≫ Functor.isoWhiskerLeft ι' (Functor.isoWhiskerRight e (O.push j)) ≪≫
    Functor.isoWhiskerLeft ι' (Functor.leftUnitor _)⟩

/-- **Immersions with closed support.** -/
theorem nonempty_bangIsoPush_of_isImmersion (g : X ⟶ Y) [IsImmersion (toSchemeHom g)]
    (U : X.obj.left.Opens) (hU : IsClosed (toSchemeHom g '' (U : Set X.obj.left)ᶜ)) :
    Nonempty ((O.vanishesOn X U).ι ⋙ O.bang g ≅ (O.vanishesOn X U).ι ⋙ O.push g) := by
  let V : Y.obj.left.Opens := (toSchemeHom g).coborderRange
  let W : Y.obj.left.Opens := ⟨_, hU.isOpen_compl⟩
  let i : X ⟶ restrictOpen Y V := ObjectProperty.homMk (Over.homMk
    (toSchemeHom g).liftCoborder
    ((Scheme.Hom.liftCoborder_ι_assoc (toSchemeHom g) Y.obj.hom).trans (Over.w g.hom)))
  have hi : i ≫ openInclusion Y V = g :=
    ObjectProperty.hom_ext _ (Over.OverMorphism.ext (Scheme.Hom.liftCoborder_ι (toSchemeHom g)))
  have : IsClosedImmersion (toSchemeHom i) :=
    inferInstanceAs (IsClosedImmersion (toSchemeHom g).liftCoborder)
  let P := O.vanishesOn (restrictOpen Y V) (toSchemeHom (openInclusion Y V) ⁻¹ᵁ W)
  let F : (O.vanishesOn X U).FullSubcategory ⥤ P.FullSubcategory :=
    P.lift ((O.vanishesOn X U).ι ⋙ O.push i) fun A => O.vanishesOn_push i <|
      O.vanishesOn_mono (fun p hp => by
        by_contra hp'
        exact hp ⟨p, hp', (congrArg (fun m : X ⟶ Y => toSchemeHom m p) hi).symm⟩) A.property
  obtain ⟨ej⟩ := O.nonempty_bangIsoPush_openInclusion Y V W fun p => by
    by_cases hp : p ∈ toSchemeHom g '' (U : Set X.obj.left)ᶜ
    · obtain ⟨q, -, rfl⟩ := hp
      exact Or.inr (subset_coborder ⟨q, rfl⟩)
    · exact Or.inl hp
  refine ⟨Functor.isoWhiskerLeft _ ((O.nonempty_bangComp_eq i _ hi).some.symm ≪≫
      Functor.isoWhiskerRight (O.bangIsoPush_of_isClosedImmersion i).some _) ≪≫ ?_ ≪≫
    Functor.isoWhiskerLeft _ (O.nonempty_pushComp_eq i _ hi).some⟩
  exact Functor.isoWhiskerLeft F ej

end ClassicalLanglands.ProperComparison.Operations
