/-
The vacuum sector axiom on a product of two sectors, at the two outer ends.
-/
import Canon.Lemmas.ConformalNet.Coercions
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorFaithful
import Canon.Lemmas.VonNeumann.SpatialTensor.Separable
import Canon.Lemmas.VonNeumann.SpatialTensor.Unit
import Canon.Lemmas.VonNeumann.StandardForm.Existence

/-!
# The outer ends of a product of two vacuum sectors

An upper interval of a defect acts faithfully on a vacuum sector, so the standard form of its
algebra is one of its image. The tensor product of this standard form with one of any algebra on a
separable space carries the representation of the double in one factor.

## Main results

* `FieldTheoryResults.ConformalNets.extendsToDouble_leftFactor`,
  `FieldTheoryResults.ConformalNets.extendsToDouble_rightFactor`: an extension to a double passes to one
  factor of a spatial tensor product through a faithful representation.
* `FieldTheoryResults.ConformalNets.extendsToDouble_upper_tensor_lo`,
  `FieldTheoryResults.ConformalNets.extendsToDouble_upper_tensor_hi`: the vacuum sector axiom at the outer
  ends of a product of two vacuum sectors.
-/

open Set VonNeumannAlgebra
open scoped InnerProductSpace

noncomputable section

namespace FieldTheoryResults.ConformalNets

open ConformalNet

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar instHomCoe instElementsCoe instElementsRepCoe

variable {A : Net} {L D : Interval} {M : VonNeumannAlgCat.{0}}
  {X Y : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
  [TopologicalSpace.SeparableSpace X] [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
  [CompleteSpace Y] [TopologicalSpace.SeparableSpace Y]
  (π : M.alg.toStarSubalgebra →⋆ₐ[ℂ] (X →L[ℂ] X)) (hπ : IsNormalMap fun x => π x)
  (N : VonNeumannAlgebra Y) {j : (A.alg L).Elements → M.Elements} {σ τ : Interval.Emb L D}

/-- An extension to a double passes to the left factor of a spatial tensor product through a
faithful normal representation. -/
theorem extendsToDouble_leftFactor (hi : Function.Injective π)
    (h : A.ExtendsToDouble M j σ τ) :
    A.ExtendsToDouble ⟨HilbertTensor X Y, spatialTensor (IsNormalMap.range π hπ) N⟩
      (fun x => leftFactor N (IsNormalMap.toRange π hπ (j x))) σ τ := by
  obtain ⟨S, Φ, hΦ, hσ, hτ⟩ := h
  have hb : Function.Bijective (IsNormalMap.toRange π hπ).toStarAlgHom :=
    ⟨fun a b hab => hi (congrArg Subtype.val hab), IsNormalMap.toRange_surjective π hπ⟩
  obtain ⟨e, he₁, he₂⟩ := (IsNormalMap.toRange π hπ).exists_inverse hb
  have hej : ∀ y, e (IsNormalMap.toRange π hπ y) = y := fun y => congrArg (fun f => f y) he₁
  have heb : Function.Bijective e.toStarAlgHom := Function.bijective_iff_has_inverse.2
    ⟨IsNormalMap.toRange π hπ, fun y => congrArg (fun f => f y) he₂, hej⟩
  obtain ⟨T⟩ := nonempty_standardForm N
  obtain ⟨P, U, hl, -, hl', -⟩ := (S.pullback e heb).exists_tensor T
  let Ψ : (A.alg D).Elements →⋆ₐ[ℂ] (HilbertTensor S.space T.space →L[ℂ] _) :=
    (leftAmpHom (IsNormalMap.range Φ hΦ) T.space).comp (IsNormalMap.toRange Φ hΦ).toStarAlgHom
  let Φ' : (A.alg D).Elements →⋆ₐ[ℂ] (P.space →L[ℂ] P.space) :=
    U.symm.conjStarAlgEquiv.toStarAlgHom.comp Ψ
  have hval : ∀ z v, U (Φ' z v) = Ψ z (U v) := fun z v => U.apply_symm_apply _
  let u : P.space →L[ℂ] HilbertTensor S.space T.space :=
    U.toContinuousLinearEquiv.toContinuousLinearMap
  have hu : ‖u‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
    rw [one_mul]; exact (U.norm_map v).le
  have hΦe : (fun z => Φ' z) = fun z => u.adjoint ∘L Ψ z ∘L u := funext fun z =>
    ContinuousLinearMap.ext fun v => ext_inner_left ℂ fun w => by
      show ⟪w, Φ' z v⟫_ℂ = ⟪w, u.adjoint (Ψ z (u v))⟫_ℂ
      rw [ContinuousLinearMap.adjoint_inner_right]
      exact (U.inner_map_map _ _).symm.trans (congrArg _ (hval z v))
  have hΨ : IsNormalMap fun z => Ψ z :=
    (isNormalMap_leftAmp _).comp (IsNormalMap.toRange Φ hΦ)
  refine ⟨P, Φ', hΦe ▸ hΨ.compress u hu, fun x => ContinuousLinearMap.ext fun v => ?_,
    fun x => ContinuousLinearMap.ext fun v => ?_⟩
  all_goals refine U.injective ((hval _ v).trans ?_)
  · refine Eq.trans ?_ (hl _ v).symm
    show leftAmp (Φ (A.map σ x)) (U v) =
      leftAmp (S.rep (e (IsNormalMap.toRange π hπ (j x)))) (U v)
    rw [hej, hσ]
  · refine Eq.trans ?_ (hl' _ v).symm
    show leftAmp (Φ (A.map τ x)) (U v) =
      leftAmp (S.right (e (IsNormalMap.toRange π hπ (j x)))).unop (U v)
    rw [hej, hτ]

/-- An extension to a double passes to the right factor of a spatial tensor product through a
faithful normal representation. -/
theorem extendsToDouble_rightFactor (hi : Function.Injective π)
    (h : A.ExtendsToDouble M j σ τ) :
    A.ExtendsToDouble ⟨HilbertTensor Y X, spatialTensor N (IsNormalMap.range π hπ)⟩
      (fun x => rightFactor N (IsNormalMap.toRange π hπ (j x))) σ τ := by
  obtain ⟨S, Φ, hΦ, hσ, hτ⟩ := h
  have hb : Function.Bijective (IsNormalMap.toRange π hπ).toStarAlgHom :=
    ⟨fun a b hab => hi (congrArg Subtype.val hab), IsNormalMap.toRange_surjective π hπ⟩
  obtain ⟨e, he₁, he₂⟩ := (IsNormalMap.toRange π hπ).exists_inverse hb
  have hej : ∀ y, e (IsNormalMap.toRange π hπ y) = y := fun y => congrArg (fun f => f y) he₁
  have heb : Function.Bijective e.toStarAlgHom := Function.bijective_iff_has_inverse.2
    ⟨IsNormalMap.toRange π hπ, fun y => congrArg (fun f => f y) he₂, hej⟩
  obtain ⟨T⟩ := nonempty_standardForm N
  obtain ⟨P, U, -, hr, -, hr', -⟩ := T.exists_tensor (S.pullback e heb)
  let Ψ : (A.alg D).Elements →⋆ₐ[ℂ] (HilbertTensor T.space S.space →L[ℂ] _) :=
    (rightAmpHom T.space (IsNormalMap.range Φ hΦ)).comp (IsNormalMap.toRange Φ hΦ).toStarAlgHom
  let Φ' : (A.alg D).Elements →⋆ₐ[ℂ] (P.space →L[ℂ] P.space) :=
    U.symm.conjStarAlgEquiv.toStarAlgHom.comp Ψ
  have hval : ∀ z v, U (Φ' z v) = Ψ z (U v) := fun z v => U.apply_symm_apply _
  let u : P.space →L[ℂ] HilbertTensor T.space S.space :=
    U.toContinuousLinearEquiv.toContinuousLinearMap
  have hu : ‖u‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
    rw [one_mul]; exact (U.norm_map v).le
  have hΦe : (fun z => Φ' z) = fun z => u.adjoint ∘L Ψ z ∘L u := funext fun z =>
    ContinuousLinearMap.ext fun v => ext_inner_left ℂ fun w => by
      show ⟪w, Φ' z v⟫_ℂ = ⟪w, u.adjoint (Ψ z (u v))⟫_ℂ
      rw [ContinuousLinearMap.adjoint_inner_right]
      exact (U.inner_map_map _ _).symm.trans (congrArg _ (hval z v))
  have hΨ : IsNormalMap fun z => Ψ z :=
    (isNormalMap_rightAmp _).comp (IsNormalMap.toRange Φ hΦ)
  refine ⟨P, Φ', hΦe ▸ hΨ.compress u hu, fun x => ContinuousLinearMap.ext fun v => ?_,
    fun x => ContinuousLinearMap.ext fun v => ?_⟩
  all_goals refine U.injective ((hval _ v).trans ?_)
  · refine Eq.trans ?_ (hr _ v).symm
    show rightAmp (Φ (A.map σ x)) (U v) =
      rightAmp (S.rep (e (IsNormalMap.toRange π hπ (j x)))) (U v)
    rw [hej, hσ]
  · refine Eq.trans ?_ (hr' _ v).symm
    show rightAmp (Φ (A.map τ x)) (U v) =
      rightAmp (S.right (e (IsNormalMap.toRange π hπ (j x)))).unop (U v)
    rw [hej, hτ]

variable {B C : Net} {D₁ : BicolouredNet A B} {D₂ : BicolouredNet B C}

/-- **The white end of a product.** For a vacuum sector of a defect and an upper interval reaching
no further than `-1` on the white side, the vacuum sector axiom holds in the left factor of the
tensor product of its image with any algebra on a separable space. -/
theorem extendsToDouble_upper_tensor_lo {H : Sector D₁ D₁} (hH : H.IsVacuum)
    [TopologicalSpace.SeparableSpace H.space] (hB : B.IsConformal) (hD : D₁.IsDefect)
    {I : BiInterval} (hI : I.IsUpper) (hlo : -1 ≤ I.lo) {m : ℝ} (h : I.lo < m) (h' : m < 0) :
    A.ExtendsToDouble
      ⟨HilbertTensor H.space Y,
        spatialTensor (IsNormalMap.range (H.upper I hI) (H.upper_normal I hI)) N⟩
      (fun x => leftFactor N ⟨H.upper I hI (D₁.white (I.initialWhite h h') x),
        IsNormalMap.mem_range.2 ⟨_, rfl⟩⟩)
      (Interval.Emb.incl (J := (I.toInterval.initial h).doubleLo)
        (by simp only [Interval.doubleLo, Interval.initial]; linarith) (le_refl m))
      (I.toInterval.initial h).reflectLo :=
  extendsToDouble_leftFactor (H.upper I hI) (H.upper_normal I hI) N
    (injective_upper_of_lo hH hB hD hI hlo) (hD.vacuumSectorLo I h h' hI.1)

/-- **The black end of a product.** For a vacuum sector of a defect and an upper interval reaching
no further than `1` on the black side, the vacuum sector axiom holds in the right factor of the
tensor product of any algebra on a separable space with its image. -/
theorem extendsToDouble_upper_tensor_hi {K : Sector D₂ D₂} (hK : K.IsVacuum)
    [TopologicalSpace.SeparableSpace K.space] (hB : B.IsConformal) (hD : D₂.IsDefect)
    {I : BiInterval} (hI : I.IsUpper) (hhi : I.hi ≤ 1) {m : ℝ} (h : 0 < m) (h' : m < I.hi) :
    C.ExtendsToDouble
      ⟨HilbertTensor Y K.space,
        spatialTensor N (IsNormalMap.range (K.upper I hI) (K.upper_normal I hI))⟩
      (fun x => rightFactor N ⟨K.upper I hI (D₂.black (I.finalBlack h h') x),
        IsNormalMap.mem_range.2 ⟨_, rfl⟩⟩)
      (Interval.Emb.incl (J := (I.toInterval.final h').doubleHi) (le_refl m)
        (by simp only [Interval.doubleHi, Interval.final]; linarith))
      (I.toInterval.final h').reflectHi :=
  extendsToDouble_rightFactor (K.upper I hI) (K.upper_normal I hI) N
    (injective_upper_of_hi hK hB hD hI hhi) (hD.vacuumSectorHi I h h' hI.1)

end FieldTheoryResults.ConformalNets

end
