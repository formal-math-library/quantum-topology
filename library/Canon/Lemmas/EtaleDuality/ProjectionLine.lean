import Canon.Lemmas.EtaleDuality.DualProjectiveLine

/-!
# The projection formula for projective lines

Let `f : P ⟶ S` be a projective line over a noetherian scheme over an algebraically closed field.
The derived direct image of `f^* A ⊗ K` is the tensor product of `A` and the direct image of `K`.

## Main results

* `EtaleDuality.bijective_whiskerRight_pull`: tensor products of universal arrows to inverse images.
* `EtaleDuality.nonempty_push_tensor_iso`: the projection formula.
-/

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry Functor.LaxMonoidal
open DerivedCategory MonoidalClosed ComparisonTheorems.GeometricCanonicalBasis

set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace EtaleDuality

attribute [local instance] hasDerivedCategory Sheaf.monoidalCategory Sheaf.symmetricCategory
  derivedMonoidal

variable {κ : Type u} [Field κ]

/-- Let `η` be a universal arrow from a complex `K` to the inverse image of a complex `P`. If base
change holds for étale morphisms, then the tensor product of `η` with an inverse image is universal
too. -/
theorem bijective_whiskerRight_pull {T Y : Scheme.{u}} {f : T ⟶ Y}
    (h : ∀ {V T' : Scheme.{u}} {j' : T' ⟶ T} {f' : T' ⟶ V} {j : V ⟶ Y} [Etale j] [IsAffine V]
      (sq : IsPullback j' f' f j) (Z : EtaleComplex κ V),
        IsIso ((EtaleComplex.baseChange sq.w.symm).app Z))
    {K : EtaleComplex κ T} {P : EtaleComplex κ Y} {η : K ⟶ (EtaleComplex.pull κ f).obj P}
    (hη : (EtaleComplex.pull κ f).IsUniversalArrowTo η) (b : ℤ) [K.obj.IsLE b]
    (M : DerivedCategory (EtaleSheaf κ Y)) (N : EtaleComplex κ Y) :
    Function.Bijective fun t : P.obj ⊗ M ⟶ N.obj ↦
      (η.hom ▷ (EtaleSheaf.pull κ f).mapDerivedCategory.obj M ≫
        μ (EtaleSheaf.pull κ f).mapDerivedCategory P.obj M) ≫
          (EtaleSheaf.pull κ f).mapDerivedCategory.map t := by
  obtain ⟨a, ha⟩ := ((EtaleComplex.pull κ f).obj N).2
  let L : EtaleComplex κ T := ⟨(ihom K.obj).obj ((EtaleComplex.pull κ f).obj N).obj, a - b,
    DerivedTensor.isGE_ihom.{u} K.obj _ b a⟩
  obtain ⟨c, hc⟩ := (EtaleSheaf.pullPushAdj κ f).exists_bijective_map_comp L
  obtain ⟨ψ, hψ⟩ := exists_ihom_hom (F := (EtaleSheaf.pull κ f).mapDerivedCategory) (P := P.obj)
    (W := N.obj) η.hom c hc
  have : IsIso ψ := isIso_of_bijective_shriek ψ fun {V} j _ _ n ↦ (hψ _).2 (by
    have sq := IsPullback.of_hasPullback f j
    have (Z : EtaleComplex κ V) := h sq Z
    have : (EtaleSheaf.pullSquareIso κ sq.w).symm.hom.IsMonoidal :=
      inferInstanceAs (EtaleSheaf.pullSquareIso κ sq.w).inv.IsMonoidal
    have := DerivedTensor.isMonoidal_squareIso (EtaleSheaf.pullSquareIso κ sq.w).symm
    obtain ⟨m, rfl⟩ : ∃ m, -m = n := ⟨-n, neg_neg n⟩
    obtain ⟨b⟩ := DerivedTensor.nonempty_single_tensor_single (C := EtaleSheaf κ V) (-m)
    let M : DerivedCategory (EtaleSheaf κ V) := (singleFunctor _ (-m)).obj (𝟙_ _)
    let W : EtaleComplex κ V := (EtaleComplex.pull κ j).obj N
    obtain ⟨d⟩ := DerivedTensor.nonempty_single_tensor_iso_shift m (W⟦-m⟧).obj
    have hu := (EtaleSheaf.shriekPullAdj κ j).mapDerived.isUniversalArrowTo_unit M
    exact bijective_whiskerRight_of_square
      (DerivedTensor.squareIso (EtaleSheaf.pullSquareIso κ sq.w).symm)
      (isUniversalArrowTo_derivedPull j P.obj M N.obj)
      ((EtaleSheaf.shriekPullAdj κ (pullback.fst f j)).mapDerived.isUniversalArrowTo_whiskerLeft
        (isUniversalArrowTo_derivedPull (pullback.fst f j) K.obj _)
        (isUniversalArrowTo_map_squareIso sq hu) _)
      (bijective_whiskerRight_of_invertible (β_ _ _ ≪≫ b) b
        (β_ _ _ ≪≫ d ≪≫ ((Plus.ι.commShiftIso m).app _).symm ≪≫ Plus.ι.mapIso (shiftNegShift W m))
        (bijective_map_comp_squareIso sq.w hη (W⟦-m⟧))))
  exact (hψ M).1 (asIso ψ).homToEquiv.bijective

variable {k : Type u} [Field k] [IsAlgClosed k] {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : (ℓ : k) ≠ 0)
  [Finite κ] [Algebra (ZMod ℓ) κ]

include hℓ

/-- **The projection formula** for projective lines: the direct image of the tensor product of a
bounded complex with an inverse image. -/
theorem nonempty_push_tensor_iso {P S : Scheme.{u}} [IsNoetherian S] (s : S ⟶ Spec (.of k))
    {f : P ⟶ S} (L : ProjectiveLine f) {A : EtaleComplex κ S} {K T : EtaleComplex κ P}
    (hK : ∃ b : ℤ, K.IsLE b) (e : T.obj ≅ ((EtaleComplex.pull κ f).obj A).obj ⊗ K.obj) :
    Nonempty (((EtaleComplex.push κ f).obj T).obj ≅
      A.obj ⊗ ((EtaleComplex.push κ f).obj K).obj) := by
  obtain ⟨b, hb⟩ := hK
  have hb' : K.obj.IsLE b := (isLE_iff _ _).2 ((plus_isLE_iff _ _).1 hb)
  have := L.isNoetherian
  have := L.smoothOfRelativeDimension
  have : Smooth f := SmoothOfRelativeDimension.smooth 1 f
  let F := (EtaleSheaf.pull κ f).mapDerivedCategory
  obtain ⟨η, hη⟩ := EtaleComplex.exists_projectiveLine_duality hℓ s L K
  obtain ⟨θ, hθ⟩ := EtaleComplex.exists_projectiveLine_duality hℓ s L T
  replace hη := (EtaleComplex.pull κ f).isUniversalArrowTo_commShiftIso_inv hη
  replace hθ := (EtaleComplex.pull κ f).isUniversalArrowTo_commShiftIso_inv hθ
  let Q : EtaleComplex κ S := ((EtaleComplex.push κ f).obj K)⟦(2 : ℤ)⟧
  let R : EtaleComplex κ S := ⟨Q.obj ⊗ A.obj, by
    obtain ⟨p, hp⟩ := Q.2
    obtain ⟨a, ha⟩ := A.2
    exact ⟨p + a, DerivedTensor.isGE_tensor Q.obj A.obj p a⟩⟩
  let v : K ⟶ (EtaleComplex.pull κ f).obj Q :=
    η ≫ ((EtaleComplex.pull κ f).commShiftIso (2 : ℤ)).inv.app _
  let u : T ⟶ (EtaleComplex.pull κ f).obj R := ObjectProperty.homMk
    ((e ≪≫ β_ _ _).hom ≫ v.hom ▷ F.obj A.obj ≫ μ F Q.obj A.obj)
  have hu : (EtaleComplex.pull κ f).IsUniversalArrowTo u := fun N ↦ by
    have h (X Y : EtaleComplex κ S) : Function.Bijective fun φ : X ⟶ Y ↦ Plus.ι.map φ :=
      ⟨Plus.ι.map_injective, Plus.ι.map_surjective⟩
    have h' (X Y : EtaleComplex κ P) : Function.Bijective fun φ : X ⟶ Y ↦ Plus.ι.map φ :=
      ⟨Plus.ι.map_injective, Plus.ι.map_surjective⟩
    refine (Function.Bijective.of_comp_iff' (h' _ _) _).1 ((congrArg Function.Bijective
      (funext fun φ ↦ ?_)).mpr (((e ≪≫ β_ _ _).symm.homFromEquiv.bijective.comp
        (bijective_whiskerRight_pull (fun {V T' j' f' j} _ _ sq Z ↦ by
          have := LocallyOfFiniteType.isLocallyNoetherian j
          have : IsNoetherian V := {}
          exact EtaleComplex.isIso_baseChange_smooth hℓ s sq.flip Z) hη b A.obj N)).comp (h R N)))
    exact Category.assoc _ _ _
  obtain ⟨a, ha⟩ := (hθ R).2 u
  have := hθ.isIso_of_comp (ha ▸ hu)
  obtain ⟨d⟩ := DerivedTensor.nonempty_single_tensor_iso_shift 2 ((EtaleComplex.push κ f).obj K).obj
  obtain ⟨d'⟩ := DerivedTensor.nonempty_single_tensor_iso_shift 2
    (((EtaleComplex.push κ f).obj K).obj ⊗ A.obj)
  exact ⟨(shiftFunctor _ (2 : ℤ)).preimageIso (((Plus.ι.commShiftIso (2 : ℤ)).app _).symm ≪≫
    Plus.ι.mapIso (asIso a) ≪≫
      whiskerRightIso ((Plus.ι.commShiftIso (2 : ℤ)).app _ ≪≫ d.symm) A.obj ≪≫ α_ _ _ _ ≪≫ d') ≪≫
        β_ _ _⟩

end EtaleDuality
