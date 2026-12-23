/-
Tests for tensor products of defects and duality of nets.
-/
import Canon.ConformalNet.Dual
import Canon.Lemmas.Checks.InvertibleSector
import Canon.Lemmas.ConformalNet.Dual.CentralProjection
import Canon.Lemmas.ConformalNet.Dual.IdentitySectorInvertible
import Canon.Lemmas.ConformalNet.Dual.SectorTensorFusion
import Canon.Lemmas.ConformalNet.Dual.Zigzag
import Canon.Lemmas.ConformalNet.Duality.Factors
import Canon.Lemmas.ConformalNet.LineTensor
import Canon.Lemmas.ConformalNet.Summand
import Canon.Lemmas.ConformalNet.TensorConformal
import Canon.Lemmas.ConformalNet.TensorDefect
import Canon.Lemmas.ConformalNet.TensorUnit
import Canon.Lemmas.ConformalNet.TwistedTwoPoint
import Canon.Lemmas.ConformalNet.ZeroDefect
import Canon.Lemmas.FurtherNotions.ConformalNets.DualityChoices
import Canon.Lemmas.FurtherNotions.ConformalNets.IdentityInverse
import Canon.Lemmas.FurtherNotions.ConformalNets.OneZigzag
import Canon.Lemmas.FurtherNotions.ConformalNets.WhiteKernel
import Canon.Lemmas.FieldTheoryResults.ConformalNets.DualityWitnesses
import Canon.Lemmas.FieldTheoryResults.ConformalNets.FusionDefectAxioms
import Canon.Lemmas.FieldTheoryResults.ConformalNets.HorizontalUpper
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SmallExamples
import Canon.Lemmas.VonNeumann.ConnesFusion.Faithful
import Canon.Lemmas.VonNeumann.ConnesFusion.Functoriality
import Canon.Lemmas.VonNeumann.StandardForm.Basic
import Canon.Models.ConformalNet.ConstantFusion

/-!
# Tests for duality of nets

* Any two defects have a tensor product, which is a defect and unique up to a unique isomorphism.
  The identity defect of a product of nets is the product of the identity defects, and every defect
  is its product with the identity defect of the trivial net.
* The scalars are not such a product for `ℂ²`; nor is the identity defect of the two-point net with
  the white maps alone exchanged a product for the identity defect.
* Vacuum sectors are invertible, and the identity sectors of a defect are inverted by their
  reflections. Invertible sectors are dualisable and have invertible tensor products. No sector
  between the line and a zero defect is invertible; nor is one between it and a defect with a
  nontrivial central projection.
* Every conformal net is dual to its opposite, on either side, by any evaluation and coevaluation
  defects, and the equations then hold for every choice of the products and fusions in them.
* The trivial net is not dual to itself by the evaluation defect `ℂ²`, and each of the two equations
  can hold without the other.
* If the counit and the unit of a dual have no kernels on intervals of one colour, the net is no
  proper direct sum. So the net of two points has no such dual.
-/

noncomputable section

namespace ConformalNet.DualTests

open VonNeumannAlgebra VonNeumannAlgebra.ScalarBimodule Constant TensorUnit ZeroDefect
  TwistedTwoPoint LineTensor TopologicalSpace FurtherNotions.DualityWitnesses

open scoped InnerProductSpace

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar nontrivial_scalarAlgebra

variable {A B : Net}

/-- **Any two defects have a tensor product**, between any tensor products of their nets. -/
theorem exists_tensorProduct {A A' B B' P Q : Net} (τ : Net.TensorProduct A A' P)
    (σ : Net.TensorProduct B B' Q) (D : BicolouredNet A B) (E : BicolouredNet A' B') :
    ∃ F : BicolouredNet P Q, Nonempty (BicolouredNet.TensorProduct τ σ D E F) :=
  BicolouredNet.exists_tensorProduct τ σ D E

/-- **The tensor product of two defects on separable spaces is a defect.** -/
theorem isDefect_of_tensorProduct {A A' B B' P Q : Net} {τ : Net.TensorProduct A A' P}
    {σ : Net.TensorProduct B B' Q} {D : BicolouredNet A B} {E : BicolouredNet A' B'}
    {F : BicolouredNet P Q} (t : BicolouredNet.TensorProduct τ σ D E F) (hD : D.IsDefect)
    (hE : E.IsDefect) (hDs : ∀ I, SeparableSpace (D.alg I).space)
    (hEs : ∀ I, SeparableSpace (E.alg I).space) : F.IsDefect :=
  t.isDefect hD hE hDs hEs

/-- **The tensor product is unique up to a unique isomorphism** compatible with the
identifications. -/
theorem exists_iso_of_tensorProduct {A A' B B' P Q : Net} {τ : Net.TensorProduct A A' P}
    {σ : Net.TensorProduct B B' Q} {D : BicolouredNet A B} {E : BicolouredNet A' B'}
    {F F' : BicolouredNet P Q} (t : BicolouredNet.TensorProduct τ σ D E F)
    (t' : BicolouredNet.TensorProduct τ σ D E F') :
    ∃ α : DefectIso F F', (∀ I z, t'.iso I (α.hom I z) = t.iso I z) ∧
      ∀ β : DefectIso F F', (∀ I z, t'.iso I (β.hom I z) = t.iso I z) →
        ∀ I, β.hom I = α.hom I :=
  FurtherNotions.ConformalNets.exists_iso_of_tensorProduct t t'

/-- Every defect is its tensor product with the identity defect of the trivial net. -/
theorem nonempty_tensor_unit (D : BicolouredNet A B) :
    Nonempty (BicolouredNet.TensorProduct (unitRight A) (unitRight B) D lineDefect D) :=
  ⟨defectUnitRight D⟩

/-- The scalars are not the tensor product of `ℂ²` with the scalars. -/
theorem isEmpty_tensor_line :
    IsEmpty (BicolouredNet.TensorProduct (unitRight Net.trivial) (unitRight Net.trivial) diag
        lineDefect
      lineDefect) := ⟨fun P => by
  obtain ⟨z, hz⟩ := (P.bijective BiInterval.standard).2 (leftFactor _ firstProjection)
  obtain ⟨c, rfl⟩ := isScalar_scalarAlgebra z
  have h : firstProjection = c • 1 := by
    exact injective_leftFactorHom (M := diagAlgebra.alg) (N := scalarAlgebra.alg)
      (hz.symm.trans (((map_smul (P.iso BiInterval.standard).toStarAlgHom c 1).trans
        (congrArg (c • ·) (map_one (P.iso BiInterval.standard).toStarAlgHom))).trans
        ((map_smul (leftFactorHom diagAlgebra.alg scalarAlgebra.alg).toStarAlgHom c 1).trans
          (congrArg (c • ·)
            (map_one (leftFactorHom diagAlgebra.alg scalarAlgebra.alg).toStarAlgHom))).symm))
  exact swap_firstProjection_ne (by rw [h, map_smul, map_one])⟩

/-- The identity defect of a tensor product of nets is the tensor product of their identity
defects. -/
def identityTensor {A A' P : Net} (τ : Net.TensorProduct A A' P) :
    BicolouredNet.TensorProduct τ τ (BicolouredNet.identity A) (BicolouredNet.identity A')
        (BicolouredNet.identity P) where
  iso I := τ.iso I.oriented
  bijective I := τ.bijective I.oriented
  map_left f := τ.map_left f.oriented
  map_right f := τ.map_right f.oriented
  white_left {_ I} g := τ.map_left (I.toOriented.comp g.toEmb)
  white_right {_ I} g := τ.map_right (I.toOriented.comp g.toEmb)
  black_left {_ I} g := τ.map_left (I.toOriented.comp g.toEmb)
  black_right {_ I} g := τ.map_right (I.toOriented.comp g.toEmb)

/-- So such a tensor product exists. -/
theorem nonempty_tensor_identity {A A' P : Net} (τ : Net.TensorProduct A A' P) :
    Nonempty (BicolouredNet.TensorProduct τ τ (BicolouredNet.identity A) (BicolouredNet.identity A')
      (BicolouredNet.identity P)) :=
  ⟨identityTensor τ⟩

/-- The scalars are not the tensor product of the zero defect with the scalars. -/
theorem isEmpty_tensor_zero :
    IsEmpty (BicolouredNet.TensorProduct (unitRight Net.trivial) (unitRight Net.trivial) zeroDefect
      (BicolouredNet.identity Net.trivial) (BicolouredNet.identity Net.trivial)) := ⟨fun P => by
  have h0 := congrArg (leftFactorHom zeroAlgebra.alg scalarAlgebra.alg).toStarAlgHom
    (subsingleton_zeroAlgebra.elim 0 1)
  rw [map_zero, map_one] at h0
  have h : (1 : scalarAlgebra.Elements) = 0 :=
    (P.bijective BiInterval.standard).1 ((subsingleton_of_zero_eq_one h0).elim _ _)
  refine one_ne_zero (α := ℂ) ?_
  exact congrArg (fun z : scalarAlgebra.Elements => (z.1 : ℂ →L[ℂ] ℂ) (1 : ℂ)) h⟩

/-- A white interval in the standard bicoloured one. -/
def sampleWhite : BiInterval.WhiteEmb ⟨-1, -1 / 2, by norm_num⟩ BiInterval.standard :=
  BiInterval.WhiteEmb.incl (by norm_num [BiInterval.standard]) (by norm_num)

/-- A black interval in the standard bicoloured one. -/
def sampleBlack : BiInterval.BlackEmb ⟨1 / 2, 1, by norm_num⟩ BiInterval.standard :=
  BiInterval.BlackEmb.incl (by norm_num) (by norm_num [BiInterval.standard])

/-- Exchanging the white maps alone does not give a tensor product for the identity defect. -/
theorem isEmpty_tensor_twistedWhite :
    IsEmpty (BicolouredNet.TensorProduct (unitRight twoPointNet)
      (unitRight twoPointNet) (BicolouredNet.identity twoPointNet)
          (BicolouredNet.identity Net.trivial)
      twistedWhite) := ⟨fun P => by
  let x : Plane.diag.toStarSubalgebra := ⟨Plane.first, Plane.first_mem_diag⟩
  have hx : Plane.diagPower true x ≠ x := fun h => Plane.swap_first_ne (congrArg Subtype.val h)
  have h₁ := P.white_left sampleWhite x x rfl
  have h₂ := P.black_left sampleBlack (Plane.diagPower true x) (Plane.diagPower true x) rfl
  exact hx (injective_leftFactorHom (M := Plane.diag) (N := scalarAlgebra.alg)
    (h₂.symm.trans h₁))⟩

/-- Nor does it with the trivial net as the first factor. -/
theorem isEmpty_tensor_twistedWhite_right :
    IsEmpty (BicolouredNet.TensorProduct (unitLeft twoPointNet) (unitLeft twoPointNet)
      (BicolouredNet.identity Net.trivial) (BicolouredNet.identity twoPointNet)
      twistedWhite) := ⟨fun P => by
  let x : Plane.diag.toStarSubalgebra := ⟨Plane.first, Plane.first_mem_diag⟩
  have hx : Plane.diagPower true x ≠ x := fun h => Plane.swap_first_ne (congrArg Subtype.val h)
  have h₁ := P.white_right sampleWhite x x rfl
  have h₂ := P.black_right sampleBlack (Plane.diagPower true x) (Plane.diagPower true x) rfl
  exact hx (injective_rightFactorHom (M := scalarAlgebra.alg) (N := Plane.diag)
    (h₂.symm.trans h₁))⟩

/-- A net with two trivial factors is compatibly bracketed. -/
theorem isAssociated_unit (A : Net) :
    Net.TensorProduct.IsAssociated (unitRight A) (unitRight Net.trivial) (unitRight A)
      (unitRight A) := fun I => by
  refine ⟨fun x a p ha hp => ?_, fun y a p b ha hp hb => ?_, fun z p b hp hb => ?_⟩
  · exact hp.trans (congrArg _ (injective_leftFactorHom ha))
  · rw [show b = y from injective_leftFactorHom hb, show p = a from injective_leftFactorHom hp]
    exact ha
  · have hbz : b = z :=
      injective_leftFactorHom (hb.trans (unitRight_trivial I z).symm)
    rw [hbz]
    exact hp

/-- The line is an invertible sector. -/
theorem isInvertible_line : (lineSector ℂ).IsInvertible := by
  have h : Sector.IsVerticalFusion (lineSector ℂ) (lineSector ℂ) (lineSector ℂ) :=
    ⟨standard, lineRight (lineSector ℂ).toBimodule, LinearIsometryEquiv.refl ℂ _,
      fun _ _ => rfl, fun _ _ => rfl⟩
  exact ⟨lineSector ℂ, lineSector ℂ, lineSector ℂ, ⟨h, isVacuum_lineSector⟩, h,
    isVacuum_lineSector⟩

/-- **A vacuum sector is invertible.** -/
theorem isInvertible_of_isVacuum {D : BicolouredNet A B} {V : Sector D D} (h : V.IsVacuum) :
    V.IsInvertible :=
  h.isInvertible_congrUpper (DefectIso.refl D)

/-- The plane is an invertible sector of `ℂ²`. Read above through the exchange of the coordinates it
is no vacuum sector, and still invertible. -/
theorem isInvertible_plane : diagSector.IsInvertible ∧
    (diagSector.congrUpper swapIso.over).IsInvertible ∧
      ¬ (diagSector.congrUpper swapIso.over).IsVacuum := by
  refine ⟨isInvertible_of_isVacuum isVacuum_diagSector,
    isVacuum_diagSector.isInvertible_congrUpper swapIso.over, ?_⟩
  rintro ⟨S, U, hl, hr⟩
  refine swap_firstProjection_ne (Subtype.ext (ContinuousLinearMap.ext
    fun (v : StandardForm.C2) => ?_))
  obtain ⟨w, rfl⟩ := U.surjective v
  have hc : (S.right firstProjection).unop = S.rep firstProjection :=
    S.right_of_mem_center firstProjection (mem_commutant_iff.2 fun g hg =>
      congrArg Subtype.val (isCommutative_diag ⟨g, hg⟩ firstProjection))
  exact (hl firstProjection w).symm.trans
    ((congrArg (fun T : S.space →L[ℂ] S.space => U (T w)) hc.symm).trans (hr firstProjection w))

/-- **Two invertible sectors have an invertible tensor product**, if the defects act on separable
spaces. -/
theorem exists_isTensor_isInvertible {A' B' P Q : Net} {τ : Net.TensorProduct A A' P}
    {σ : Net.TensorProduct B B' Q} {D E : BicolouredNet A B} {D' E' : BicolouredNet A' B'}
    {F G : BicolouredNet P Q} (φ : BicolouredNet.TensorProduct τ σ D D' F)
    (ψ : BicolouredNet.TensorProduct τ σ E E' G)
    (hD : ∀ I, SeparableSpace (D.alg I).space) (hD' : ∀ I, SeparableSpace (D'.alg I).space)
    (hE : ∀ I, SeparableSpace (E.alg I).space) (hE' : ∀ I, SeparableSpace (E'.alg I).space)
    {H : Sector D E} {K : Sector D' E'} (hH : H.IsInvertible) (hK : K.IsInvertible) :
    ∃ (L : Sector F G) (U : L.space ≃ₗᵢ[ℂ] HilbertTensor H.space K.space),
      Sector.IsTensor φ ψ H K L U ∧ L.IsInvertible := by
  obtain ⟨L, U, h⟩ := Sector.exists_tensorProduct φ ψ H K
  exact ⟨L, U, h, h.isInvertible hH hK⟩

/-- **Every defect between conformal nets has a left identity sector**, and its reflection is an
inverse. -/
theorem exists_leftIdentity_inverse (hA : A.IsConformal) (hB : B.IsConformal)
    {D : BicolouredNet A B} (hD : D.IsDefect) :
    ∃ (F : BicolouredNet A B) (φ : BicolouredNet.Fusion (BicolouredNet.identity A) D F)
      (L : Sector F D), L.IsLeftIdentity φ ∧ L.IsInvertible ∧
        ∀ (j : L.space ≃ₗᵢ⋆[ℂ] L.space) (hj : ∀ v, j (j v) = v),
          ∃ (V : Sector F F) (W : Sector D D), V.IsVacuum ∧ W.IsVacuum ∧
            Sector.IsVerticalFusion L (L.turned hj) V ∧
              Sector.IsVerticalFusion (L.turned hj) L W := by
  obtain ⟨F, φ, L, h⟩ := FurtherNotions.ConformalNets.exists_isLeftIdentity hA hB hD
  exact ⟨F, φ, L, h, h.isInvertible hA hD, fun _ hj =>
    FurtherNotions.ConformalNets.turned_isInverse_of_isLeftIdentity hA hD h hj⟩

/-- **Every defect between conformal nets has a right identity sector**, and its reflection is an
inverse. -/
theorem exists_rightIdentity_inverse (hA : A.IsConformal) (hB : B.IsConformal)
    {D : BicolouredNet A B} (hD : D.IsDefect) :
    ∃ (F : BicolouredNet A B) (φ : BicolouredNet.Fusion D (BicolouredNet.identity B) F)
      (L : Sector F D), L.IsRightIdentity φ ∧ L.IsInvertible ∧
        ∀ (j : L.space ≃ₗᵢ⋆[ℂ] L.space) (hj : ∀ v, j (j v) = v),
          ∃ (V : Sector F F) (W : Sector D D), V.IsVacuum ∧ W.IsVacuum ∧
            Sector.IsVerticalFusion L (L.turned hj) V ∧
              Sector.IsVerticalFusion (L.turned hj) L W := by
  obtain ⟨F, φ, L, h⟩ := FurtherNotions.ConformalNets.exists_isRightIdentity hA hB hD
  exact ⟨F, φ, L, h, h.isInvertible hB hD, fun _ hj =>
    FurtherNotions.ConformalNets.turned_isInverse_of_isRightIdentity hB hD h hj⟩

/-- An invertible sector to the trivial identity defect leaves no central projection but `0` and
`1`. -/
theorem eq_zero_or_one {F : BicolouredNet Net.trivial Net.trivial} {H : Sector F lineDefect}
    (h : H.IsInvertible) {p : (F.alg BiInterval.standard).Elements} (hp : IsStarProjection p)
    (hc : ∀ x, p * x = x * p) : p = 0 ∨ p = 1 :=
  h.eq_zero_or_one hp hc

/-- The first projection is a star projection. -/
theorem isStarProjection_first : IsStarProjection firstProjection := by
  refine ⟨Subtype.ext ?_, Subtype.ext ?_⟩
  · show StandardForm.diagOp ![1, 0] * StandardForm.diagOp ![1, 0] = StandardForm.diagOp ![1, 0]
    ext v i
    fin_cases i <;> simp [StandardForm.diagOp_apply, mul_apply_eq_comp]
  · show star (StandardForm.diagOp ![1, 0]) = StandardForm.diagOp ![1, 0]
    rw [ContinuousLinearMap.star_eq_adjoint, eq_comm, ContinuousLinearMap.eq_adjoint_iff]
    intro v w
    simp [PiLp.inner_apply, StandardForm.diagOp_apply, Fin.sum_univ_two]

/-- The first projection is not zero. -/
theorem firstProjection_ne_zero : firstProjection ≠ 0 := fun h =>
  swap_firstProjection_ne (by rw [h, map_zero])

/-- The first projection is not one. -/
theorem firstProjection_ne_one : firstProjection ≠ 1 := fun h =>
  swap_firstProjection_ne (by rw [h, map_one])

/-- An inverse of an invertible sector is invertible. -/
theorem exists_inverse_isInvertible {D E : BicolouredNet A B} {H : Sector D E} (h : H.IsInvertible)
    :
    ∃ K : Sector E D, K.IsInvertible :=
  let ⟨K, V, W, hV, hW⟩ := h
  ⟨K, H, W, V, hW, hV⟩

/-- An invertible sector is dualisable: its inverse is an adjoint of it. -/
theorem isDualizable_of_isInvertible {D E : BicolouredNet A B} {H : Sector D E}
    (h : H.IsInvertible) : H.IsDualizable :=
  Checks.InvertibleSector.isDualizable_of_isInvertible h

/-- An inverse of an invertible sector is invertible, so no sector from the trivial identity
defect to `ℂ²` is invertible either. -/
theorem not_isInvertible_toDiag (H : Sector lineDefect diag) : ¬ H.IsInvertible :=
  fun ⟨K, V, W, hV, hW⟩ =>
    (eq_zero_or_one (H := K) ⟨H, W, V, hW, hV⟩ (p := firstProjection) isStarProjection_first
      fun x => isCommutative_diag _ x).elim firstProjection_ne_zero firstProjection_ne_one

/-- The plane as a sector from `ℂ²` to the trivial identity defect. -/
def diagToLine : Sector diag lineDefect where
  space := StandardForm.C2
  white _ _ := act _
  black _ _ := act _
  upper _ _ := diagRep
  lower _ _ := act _
  white_normal _ _ := isNormalMap_act _
  black_normal _ _ := isNormalMap_act _
  upper_normal _ _ := StandardForm.diagStd.rep_normal
  lower_normal _ _ := isNormalMap_act _
  white_incl _ _ _ _ _ := rfl
  black_incl _ _ _ _ _ := rfl
  upper_incl _ _ _ _ _ := rfl
  lower_incl _ _ _ _ _ := rfl
  upper_white _ _ _ x := rep_unitMap diagRep x
  upper_black _ _ _ x := rep_unitMap diagRep x
  lower_white _ _ _ _ := rfl
  lower_black _ _ _ _ := rfl
  white_white_comm _ _ _ x _ := act_mul_comm x _
  black_black_comm _ _ _ x _ := act_mul_comm x _
  white_black_comm _ _ x _ := act_mul_comm x _
  white_upper_comm _ _ _ x _ := act_mul_comm x _
  black_upper_comm _ _ _ x _ := act_mul_comm x _
  white_lower_comm _ _ _ x _ := act_mul_comm x _
  black_lower_comm _ _ _ x _ := act_mul_comm x _
  upper_lower_comm _ _ _ _ x y := (act_mul_comm y (diagRep x)).symm

/-- No sector from `ℂ²` to the trivial identity defect is invertible. -/
theorem not_isInvertible_diag (H : Sector diag lineDefect) : ¬ H.IsInvertible := fun h =>
  (eq_zero_or_one h (p := firstProjection) isStarProjection_first
    fun x => isCommutative_diag _ x).elim firstProjection_ne_zero firstProjection_ne_one

/-- A sector to a zero defect has space zero, so none from the trivial identity defect is
invertible. -/
theorem not_isInvertible_of_zero {F : BicolouredNet Net.trivial Net.trivial}
    (h0 : (1 : (F.alg BiInterval.standard.reverse).Elements) = 0) (H : Sector lineDefect F) :
    ¬ H.IsInvertible := by
  rintro ⟨K, V, W, ⟨⟨S, R, U, -, -⟩, T, U', -, -⟩, -⟩
  have hH : ∀ v : H.space, v = 0 := fun v => by
    let π := H.lower _ BiInterval.isLower_standard_reverse
    calc v = π 1 v := by rw [map_one, one_apply_eq_self]
      _ = 0 := congrArg (fun a : H.space →L[ℂ] H.space => a v)
          ((congrArg π h0).trans (map_zero π))
  have hR : ∀ t : R.toBimodule.space, t = 0 := fun t => by
    refine congrArg (fun f : R.toBimodule.space →L[ℂ] R.toBimodule.space => f t)
      (R.ext_tmul (A := 1) (B := 0) fun ξ η => ?_)
    rw [one_apply_eq_self, zero_apply, show ξ = 0 from Subtype.ext
      (ContinuousLinearMap.ext fun w => (hH (ξ.1 w)).trans rfl)]
    exact map_zero (R.tmulₗ.flip η)
  have : Nontrivial (lineDefect.alg BiInterval.standard).space := nontrivial_scalarAlgebra
  obtain ⟨w, hw⟩ : ∃ w : T.space, ‖w‖ = 1 := IsScalar.exists_norm_eq_one T
  obtain ⟨t, ht⟩ := U.surjective (U' w)
  have h0 : U' w = 0 := by rw [← ht, hR t, map_zero]
  exact zero_ne_one (((U'.norm_map w).symm.trans (norm_eq_zero.2 h0)).symm.trans hw)

/-- No sector from the trivial identity defect to the zero defect is invertible. -/
theorem not_isInvertible_zero (H : Sector (BicolouredNet.identity Net.trivial) zeroDefect) :
    ¬ H.IsInvertible :=
  not_isInvertible_of_zero (subsingleton_zeroAlgebra.elim _ _) H

/-- The trivial identity defect is a defect. -/
theorem isDefect_line : lineDefect.IsDefect where
  locality_white _ _ _ x y := scalarAlgebra_mul_comm _ _
  locality_black _ _ _ x y := scalarAlgebra_mul_comm _ _
  locality_white_white _ _ _ x y := scalarAlgebra_mul_comm _ _
  locality_black_black _ _ _ x y := scalarAlgebra_mul_comm _ _
  locality_white_black _ _ x y := scalarAlgebra_mul_comm _ _
  additivity _ _ _ := by
    refine ⟨?_, fun Q hQ z hz => hQ (Or.inl ⟨⟨z, hz⟩, rfl⟩)⟩
    rintro z (⟨x, rfl⟩ | ⟨x, rfl⟩) <;> exact x.2
  additivity_white _ _ _ := by
    refine ⟨?_, fun Q hQ z hz => hQ (Or.inl ⟨⟨z, hz⟩, rfl⟩)⟩
    rintro z (⟨x, rfl⟩ | ⟨x, rfl⟩) <;> exact x.2
  additivity_black _ _ _ := by
    refine ⟨?_, fun Q hQ z hz => hQ (Or.inl ⟨⟨z, hz⟩, rfl⟩)⟩
    rintro z (⟨x, rfl⟩ | ⟨x, rfl⟩) <;> exact x.2
  vacuumSectorLo _ _ _ _ _ := ⟨standard, act ℂ, isNormalMap_act ℂ, fun _ => rfl, fun _ => rfl⟩
  vacuumSectorHi _ _ _ _ _ := ⟨standard, act ℂ, isNormalMap_act ℂ, fun _ => rfl, fun _ => rfl⟩

/-- The trivial products are compatibly bracketed. -/
theorem isAssociated_trivial :
    Net.TensorProduct.IsAssociated (unitRight Net.trivial) (unitRight Net.trivial)
      (unitRight Net.trivial) (unitRight Net.trivial) := fun I => by
  refine ⟨fun x a p ha hp => ?_, fun y a p b ha hp hb => ?_, fun z p b hp hb => ?_⟩
  · exact hp.trans (congrArg _ (injective_leftFactorHom ha))
  · rw [← unitRight_trivial] at ha ⊢
    have h1 := injective_leftFactorHom (ha : leftFactor _ a = leftFactor _ y)
    have h2 : p = a := injective_leftFactorHom hp
    have h3 : b = y := injective_leftFactorHom hb
    rw [h2, h1, h3]
  · rw [← unitRight_trivial] at hp hb ⊢
    have h1 : p = z := injective_leftFactorHom hp
    have h2 : b = z := injective_leftFactorHom hb
    rw [h1, h2]

/-- The trivial net is dual to itself by its identity defect. -/
theorem isDuality_trivial :
    Net.IsDuality (unitRight Net.trivial) (unitRight Net.trivial) lineDefect lineDefect :=
  ⟨⟨Net.trivial, unitRight _, unitRight _, unitRight _, unitRight _, lineDefect, lineDefect,
      defectUnitRight lineDefect, defectUnitRight lineDefect, lineDefect, lineFusion,
      lineSector ℂ, fun _ _ => rfl, unitRight_trivial, isAssociated_trivial, isDefect_line,
      isInvertible_line⟩,
    ⟨Net.trivial, unitRight _, unitRight _, unitRight _, unitRight _, lineDefect, lineDefect,
      defectUnitRight lineDefect, defectUnitRight lineDefect, lineDefect, lineFusion,
      lineSector ℂ, unitRight_trivial, fun _ _ => rfl, isAssociated_trivial, isDefect_line,
      isInvertible_line⟩, isDefect_line, isDefect_line⟩

/-- **The bracketings have to agree on every factor.** For the trivial net they do, and it is dual
to itself; an exchange on one bracketing of the two-point net spoils the agreement on the first
factor. -/
theorem isDuality_and_not_isAssociated :
    Net.IsDuality (unitRight Net.trivial) (unitRight Net.trivial)
        (BicolouredNet.identity Net.trivial) (BicolouredNet.identity Net.trivial) ∧
      ¬ Net.TensorProduct.IsAssociated (unitRight twoPointNet) (unitRight Net.trivial)
        (unitRight twoPointNet) twistedUnit :=
  ⟨isDuality_trivial, fun h =>
    have e : Plane.diagPower true ⟨Plane.first, Plane.first_mem_diag⟩ =
        ⟨Plane.first, Plane.first_mem_diag⟩ :=
      injective_leftFactorHom (M := Plane.diag) (N := scalarAlgebra.alg)
        ((h gluingInterval).1 ⟨Plane.first, Plane.first_mem_diag⟩
          ⟨Plane.first, Plane.first_mem_diag⟩ ⟨Plane.first, Plane.first_mem_diag⟩ rfl rfl)
    Plane.swap_first_ne (congrArg Subtype.val e)⟩

/-- **So do they on the middle and on the last factor**: with the two-point net there, and trivial
other factors, an exchange on one bracketing spoils the agreement as well. -/
theorem not_isAssociated_middle_and_last :
    ¬ Net.TensorProduct.IsAssociated (unitLeft twoPointNet) (unitRight twoPointNet)
        (unitRight twoPointNet) twistedUnitLeft ∧
      ¬ Net.TensorProduct.IsAssociated (unitRight Net.trivial) (unitLeft twoPointNet)
        (unitLeft twoPointNet) twistedUnitLeft := by
  let x : Plane.diag.toStarSubalgebra := ⟨Plane.first, Plane.first_mem_diag⟩
  have hx : Plane.diagPower true x ≠ x := fun h => Plane.swap_first_ne (congrArg Subtype.val h)
  have hr := injective_rightFactorHom (M := scalarAlgebra.alg) (N := Plane.diag)
  exact ⟨fun h => hx (hr ((h gluingInterval).2.1 x x x x rfl rfl rfl)),
    fun h => hx (hr ((h gluingInterval).2.2 x x x rfl rfl))⟩

/-- The trivial net has its opposite as a dual, by the evaluation and coevaluation defects. -/
theorem exists_duality_trivial :
    ∃ (T T' : Net) (τ : Net.TensorProduct Net.trivial Net.trivial.reverse T)
      (τ' : Net.TensorProduct Net.trivial.reverse Net.trivial T') (r : BicolouredNet T Net.trivial)
      (s : BicolouredNet Net.trivial T'),
      Net.IsEvaluation τ r ∧ Net.IsCoevaluation τ' s ∧ r.IsDefect ∧ s.IsDefect ∧
        Net.IsDuality τ τ' r s := by
  refine ⟨Net.trivial, Net.trivial, unitRight Net.trivial, unitRight Net.trivial, lineDefect,
    lineDefect, ?_, ?_, isDefect_line, isDefect_line, isDuality_trivial⟩
  · refine ⟨fun _ => NormalStarAlgHom.id _, fun _ => Function.bijective_id, fun _ _ _ _ => rfl,
      fun g g' _ z x h => ?_, fun {K I} g g' _ z y h => ?_⟩
    · exact injective_leftFactorHom (h : leftFactor scalarAlgebra.alg z = leftFactor _ x)
    · exact injective_leftFactorHom ((h.trans (unitRight_trivial K y).symm) :
        leftFactor scalarAlgebra.alg z = leftFactor _ y)
  · refine ⟨fun _ => NormalStarAlgHom.id _, fun _ => Function.bijective_id, fun _ _ _ _ => rfl,
      fun g g' _ z x h => ?_, fun {K I} g g' _ z y h => ?_⟩
    · exact injective_leftFactorHom (h : leftFactor scalarAlgebra.alg z = leftFactor _ x)
    · exact injective_leftFactorHom ((h.trans (unitRight_trivial K y).symm) :
        leftFactor scalarAlgebra.alg z = leftFactor _ y)

/-- An algebra identified with a product of two scalar algebras is scalar and has nonzero unit. -/
theorem isScalar_of_product {M N L : VonNeumannAlgCat.{0}} (hM : IsScalar M.alg)
    (hN : IsScalar N.alg) [Nontrivial M.space] [Nontrivial N.space]
    (e : NormalStarAlgHom L.alg (spatialTensor M.alg N.alg))
    (he : Function.Bijective e.toStarAlgHom) :
    IsScalar L.alg ∧ (1 : L.Elements) ≠ 0 := by
  refine ⟨fun x => ?_, fun h => ?_⟩
  · obtain ⟨m, hm⟩ := surjective_leftFactorHom (M := M.alg) hN (e x)
    obtain ⟨c, rfl⟩ := hM m
    refine ⟨c, he.1 ?_⟩
    rw [map_smul, map_one, ← hm, map_smul, map_one]
  · have h1 : (leftFactorHom M.alg N.alg).toStarAlgHom 1 =
        (leftFactorHom M.alg N.alg).toStarAlgHom 0 := by
      rw [map_one, map_zero, ← map_one e.toStarAlgHom, h, map_zero]
    obtain ⟨v, hv⟩ := exists_ne (0 : M.space)
    refine hv ?_
    show ((1 : M.Elements) : M.space →L[ℂ] M.space) v = 0
    rw [show (1 : M.Elements) = 0 from injective_leftFactorHom h1]
    rfl

/-- Over a scalar middle net the second defect of a fusion is not lost. -/
theorem right_ne_zero {A B C : Net} {D : BicolouredNet A B} {E : BicolouredNet B C}
    {F : BicolouredNet A C}
    (φ : BicolouredNet.Fusion D E F) (hB : IsScalar (B.alg gluingInterval).alg)
    [Nontrivial (B.alg gluingInterval).space]
    (hD : (1 : (D.alg BiInterval.standard).Elements) ≠ 0)
    {z : (E.alg BiInterval.standard.rightPart).Elements} (hz : z ≠ 0) :
    φ.right BiInterval.standard z ≠ 0 := by
  intro h
  obtain ⟨H, K, ⟨S, U, hU, -⟩, ⟨T, W, hW, -⟩, G, π, -, -, -, hr⟩ := φ.realised
  obtain ⟨v, hv⟩ : ∃ v : G.std.space, ‖v‖ = 1 := IsScalar.exists_norm_eq_one G.std
  obtain ⟨u, hu⟩ : ∃ u : H.space, u ≠ 0 := by
    by_contra hall
    push Not at hall
    refine hD (S.rep_injective (ContinuousLinearMap.ext fun w => U.injective ?_))
    exact (hall _).trans (hall _).symm
  refine hz (E.map_injective (BiInterval.Emb.incl (I := BiInterval.standard.rightPart)
    (J := BiInterval.standard) (by norm_num [BiInterval.standard, BiInterval.rightPart]) le_rfl) ?_)
  refine (T.rep_injective (ContinuousLinearMap.ext fun w => W.injective ?_)).trans
    (map_zero _).symm
  rw [map_zero]
  refine ((hW _ w).trans ?_).trans (map_zero W).symm
  show K.upper _ BiInterval.isUpper_standard (E.map _ z) (W w) = 0
  refine (congrArg (fun a : K.space →L[ℂ] K.space => a (W w))
    (K.upper_incl BiInterval.isUpper_rightPart BiInterval.isUpper_standard _ _ z)).trans ?_
  have h1 := hr z (hB.vector G.std H.firstBimodule v u) (W w)
  rw [h, map_zero, zero_apply] at h1
  have h2 := (hB.inner_tmul G.product hv _ _ _ _).symm.trans (inner_self_eq_zero.2 h1.symm)
  simp only [mul_eq_zero, inner_self_eq_zero] at h2
  refine inner_self_eq_zero.1 (h2.resolve_left fun hu' => hu ?_)
  change ⟪v, v⟫_ℂ • u = 0 at hu'
  rw [inner_self_eq_norm_sq_to_K, hv] at hu'
  simpa using hu'

/-- With `ℂ²` as evaluation defect the first zigzag of the trivial net is no identity. -/
theorem not_satisfiesZigzag_diag :
    ¬ Net.SatisfiesZigzag (unitRight Net.trivial) (unitRight Net.trivial) diag lineDefect := by
  rintro ⟨P, ρ, κ, π, π', X, Y, tX, tY, F, φ, H, -, -, -, -, hH⟩
  have hn : ∀ I, Nontrivial (Net.trivial.alg I).space := fun _ => nontrivial_scalarAlgebra
  have hn' : Nontrivial (lineDefect.alg BiInterval.standard.rightPart).space :=
    nontrivial_scalarAlgebra
  have hn'' : ∀ I, Nontrivial ((BicolouredNet.identity Net.trivial).alg I).space := fun _ =>
    nontrivial_scalarAlgebra
  have hP := isScalar_of_product (M := Net.trivial.alg gluingInterval)
    (N := Net.trivial.alg gluingInterval) isScalar_scalarAlgebra isScalar_scalarAlgebra
    (π.iso gluingInterval) (π.bijective _)
  have : Nontrivial (P.alg gluingInterval).space := by
    by_contra hs
    rw [not_nontrivial_iff_subsingleton] at hs
    exact hP.2 (Subtype.ext (Subsingleton.elim _ _))
  obtain ⟨z, hz⟩ := (tY.bijective BiInterval.standard.rightPart).2
    (leftFactor _ firstProjection)
  let i := leftFactorHom diagAlgebra.alg scalarAlgebra.alg
  have hi : Function.Injective i.toStarAlgHom := injective_leftFactorHom
  have hzp : IsStarProjection z := ⟨(tY.bijective _).1 (by
      rw [map_mul, hz]
      exact ((map_mul i.toStarAlgHom _ _).symm.trans
        (congrArg i.toStarAlgHom isStarProjection_first.isIdempotentElem))),
    (tY.bijective _).1 (by
      rw [map_star, hz]
      exact ((map_star i.toStarAlgHom _).symm.trans
        (congrArg i.toStarAlgHom isStarProjection_first.isSelfAdjoint)))⟩
  have hz0 : z ≠ 0 := fun h => firstProjection_ne_zero (hi (by
    rw [map_zero]; rw [h, map_zero] at hz; exact hz.symm))
  have hz1 : 1 - z ≠ 0 := fun h => firstProjection_ne_one (hi (by
    rw [map_one]; rw [← sub_eq_zero.1 h, map_one] at hz; exact hz.symm))
  have hX : ∀ I, IsScalar (X.alg I).alg ∧ (1 : (X.alg I).Elements) ≠ 0 := fun I =>
    isScalar_of_product (M := (BicolouredNet.identity Net.trivial).alg I) (N := lineDefect.alg I)
      isScalar_scalarAlgebra isScalar_scalarAlgebra (tX.iso I) (tX.bijective I)
  set q := (φ.right BiInterval.standard).toStarAlgHom z with hq
  have hcomm : ∀ x, q * x = x * q := by
    intro x
    let Q := (generated {(q.1 : (F.alg BiInterval.standard).space →L[ℂ] _)}).commutant
    have hQ : ∀ g : (F.alg BiInterval.standard).Elements, q * g = g * q → g.1 ∈ Q := fun g hg =>
      mem_commutant_generated_iff.2 fun s hs => by
        rw [Set.mem_singleton_iff.1 hs]
        have hqs : star q = q := by rw [hq, ← map_star, hzp.isSelfAdjoint.star_eq]
        exact ⟨congrArg Subtype.val hg, by
          rw [show star q.1 = q.1 from congrArg Subtype.val hqs]; exact congrArg Subtype.val hg⟩
    have hle : (F.alg BiInterval.standard).alg ≤ Q := (φ.generate BiInterval.standard).2 (by
      rintro _ (⟨m, rfl⟩ | ⟨n, rfl⟩)
      · obtain ⟨c, rfl⟩ := (hX _).1 m
        exact hQ _ (by rw [map_smul, map_one, mul_smul_comm, smul_mul_assoc, mul_one, one_mul])
      · refine hQ _ ?_
        rw [hq, ← map_mul, ← map_mul]
        congr 1
        refine (tY.bijective _).1 ?_
        obtain ⟨m, hm⟩ := surjective_leftFactorHom (M := diagAlgebra.alg) (N := scalarAlgebra.alg)
          isScalar_scalarAlgebra (tY.iso BiInterval.standard.rightPart n)
        rw [map_mul, map_mul, hz, ← hm]
        exact (map_mul i.toStarAlgHom _ _).symm.trans
          ((congrArg i.toStarAlgHom (isCommutative_diag _ _)).trans (map_mul i.toStarAlgHom _ _)))
    exact Subtype.ext ((mem_commutant_generated_iff.1 (hle x.2)) q.1 rfl).1
  refine (eq_zero_or_one hH (p := q) ⟨?_, ?_⟩ hcomm).elim ?_ ?_
  · show q * q = q
    rw [hq, ← map_mul, hzp.isIdempotentElem]
  · show star q = q
    rw [hq, ← map_star, hzp.isSelfAdjoint.star_eq]
  · exact right_ne_zero φ hP.1 (hX _).2 hz0
  · intro h
    refine right_ne_zero φ hP.1 (hX _).2 hz1 ?_
    show (φ.right BiInterval.standard).toStarAlgHom (1 - z) = 0
    rw [map_sub, map_one, ← hq, h, sub_self]

/-- With the zero defect as evaluation defect the first zigzag is no identity, so this defect does
not make the trivial net dual to itself. -/
theorem not_isDuality_zero :
    ¬ Net.SatisfiesZigzag (unitRight Net.trivial) (unitRight Net.trivial) zeroDefect
        (BicolouredNet.identity Net.trivial) ∧
      ¬ Net.IsDuality (unitRight Net.trivial) (unitRight Net.trivial) zeroDefect
        (BicolouredNet.identity Net.trivial) := by
  refine and_iff_left_of_imp (fun h h' => h h'.1) |>.2 ?_
  rintro ⟨P, ρ, κ, π, π', X, Y, tX, tY, F, φ, H, -, -, -, -, K, V, W, hV, hW⟩
  refine not_isInvertible_of_zero ?_ K ⟨H, W, V, hW, hV⟩
  have h1 : ∀ I, (1 : (Y.alg I).Elements) = 0 := fun I => (tY.bijective I).1 <| by
    rw [map_one, map_zero,
      ← map_one (leftFactorHom (zeroDefect.alg I).alg
        ((BicolouredNet.identity Net.trivial).alg I).alg).toStarAlgHom,
      show (1 : (zeroDefect.alg I).Elements) = 0 from subsingleton_zeroAlgebra.elim _ _, map_zero]
  rw [← map_one (φ.right BiInterval.standard.reverse).toStarAlgHom, h1, map_zero]

/-- So with `ℂ²` as evaluation defect the trivial net is not dual to itself. -/
theorem not_isDuality_diag :
    ¬ Net.IsDuality (unitRight Net.trivial) (unitRight Net.trivial) diag lineDefect :=
  fun h => not_satisfiesZigzag_diag h.1

/-- **Every conformal net is dual to its opposite, on either side**, by any evaluation and any
coevaluation defect. -/
theorem isDuality_of_isConformal {T T' : Net} {τ : Net.TensorProduct A A.reverse T}
    {τ' : Net.TensorProduct A.reverse A T'} {r : BicolouredNet T Net.trivial}
    {s : BicolouredNet Net.trivial T'} (hA : A.IsConformal) (hr : Net.IsEvaluation τ r)
    (hs : Net.IsCoevaluation τ' s) :
    Net.IsDuality τ τ' r s ∧ Net.IsDuality τ.swap τ'.swap r s :=
  ⟨hA.isDuality hr hs, FurtherNotions.ConformalNets.isDuality_swap (hA.isDuality hr hs)⟩

/-- So the two-point net is dual to its opposite. -/
theorem exists_duality_twoPoint :
    ∃ (T T' : Net) (τ : Net.TensorProduct SmallNets.twoPointNet SmallNets.twoPointNet.reverse T)
      (τ' : Net.TensorProduct SmallNets.twoPointNet.reverse SmallNets.twoPointNet T')
      (r : BicolouredNet T Net.trivial) (s : BicolouredNet Net.trivial T'),
      r.IsDefect ∧ s.IsDefect ∧ Net.IsDuality τ τ' r s := by
  obtain ⟨T, T', τ, τ', r, s, -, -, hr, hs, h⟩ :=
    FieldTheoryResults.ConformalNets.SmallExamples.isConformal_twoPointNet.exists_isDuality
  exact ⟨T, T', τ, τ', r, s, hr, hs, h⟩

/-- **The first duality equation holds for every choice** of the products and of the fusion in it,
if the nets are conformal. -/
theorem isInvertible_of_isDuality {T T' P : Net} {τ : Net.TensorProduct A B T}
    {τ' : Net.TensorProduct B A T'} {r : BicolouredNet T Net.trivial}
    {s : BicolouredNet Net.trivial T'} (h : Net.IsDuality τ τ' r s) (hA : A.IsConformal)
    (hT : T.IsConformal) {ρ : Net.TensorProduct A Net.trivial A}
    {κ : Net.TensorProduct Net.trivial A A} {π : Net.TensorProduct T A P}
    {π' : Net.TensorProduct A T' P} {X : BicolouredNet A P} {Y : BicolouredNet P A}
    {F : BicolouredNet A A} (hρ : ∀ I x, ρ.iso I x = leftFactor _ x)
    (hκ : ∀ I x, κ.iso I x = rightFactor _ x) (hass : τ.IsAssociated τ' π π')
    (tX : BicolouredNet.TensorProduct ρ π' (BicolouredNet.identity A) s X)
    (tY : BicolouredNet.TensorProduct π κ r (BicolouredNet.identity A) Y)
    (φ : BicolouredNet.Fusion X Y F) :
    F.IsDefect ∧ ∃ H : Sector F (BicolouredNet.identity A), H.IsInvertible := by
  obtain ⟨F₀, h₀, hd, hH⟩ := (satisfiesZigzag_iff_exists τ τ' r s).1 h.1
  obtain ⟨i⟩ := h₀.nonempty_iso hA hT ⟨P, ρ, κ, π, π', X, Y, ⟨tX⟩, ⟨tY⟩, ⟨φ⟩, hρ, hκ, hass⟩
  exact ⟨isDefect_of_iso hd i, exists_isInvertible_of_iso i.symm hH⟩

/-- **The second duality equation holds for every choice** of the products and of the fusion in it,
if the nets are conformal. -/
theorem isInvertible_of_isDuality' {T T' P : Net} {τ : Net.TensorProduct A B T}
    {τ' : Net.TensorProduct B A T'} {r : BicolouredNet T Net.trivial}
    {s : BicolouredNet Net.trivial T'} (h : Net.IsDuality τ τ' r s) (hB : B.IsConformal)
    (hT' : T'.IsConformal) {κ : Net.TensorProduct Net.trivial B B}
    {ρ : Net.TensorProduct B Net.trivial B} {π : Net.TensorProduct T' B P}
    {π' : Net.TensorProduct B T P} {X : BicolouredNet B P} {Y : BicolouredNet P B}
    {F : BicolouredNet B B} (hκ : ∀ I x, κ.iso I x = rightFactor _ x)
    (hρ : ∀ I x, ρ.iso I x = leftFactor _ x) (hass : τ'.IsAssociated τ π π')
    (tX : BicolouredNet.TensorProduct κ π s (BicolouredNet.identity B) X)
    (tY : BicolouredNet.TensorProduct π' ρ (BicolouredNet.identity B) r Y)
    (φ : BicolouredNet.Fusion X Y F) :
    F.IsDefect ∧ ∃ H : Sector F (BicolouredNet.identity B), H.IsInvertible := by
  obtain ⟨F₀, h₀, hd, hH⟩ := (satisfiesZigzag'_iff_exists τ τ' r s).1 h.2.1
  obtain ⟨i⟩ := h₀.nonempty_iso hB hT' ⟨P, κ, ρ, π, π', X, Y, ⟨tX⟩, ⟨tY⟩, ⟨φ⟩, hκ, hρ, hass⟩
  exact ⟨isDefect_of_iso hd i, exists_isInvertible_of_iso i.symm hH⟩

/-- **The zigzag of a conformal net is the weak unit**: the identity defect with a segment put in at
the colour change. -/
theorem nonempty_fusion_stretched {T T' P : Net} {τ : Net.TensorProduct A A.reverse T}
    {τ' : Net.TensorProduct A.reverse A T'} {r : BicolouredNet T Net.trivial}
    {s : BicolouredNet Net.trivial T'} {π : Net.TensorProduct T A P}
    {π' : Net.TensorProduct A T' P} {X : BicolouredNet A P} {Y : BicolouredNet P A}
    (hA : A.IsConformal) (hr : Net.IsEvaluation τ r) (hs : Net.IsCoevaluation τ' s)
    (hass : τ.IsAssociated τ' π π')
    (tX : BicolouredNet.TensorProduct (unitRight A) π' (BicolouredNet.identity A) s X)
    (tY : BicolouredNet.TensorProduct π (unitLeft A) r (BicolouredNet.identity A) Y) :
    Nonempty (BicolouredNet.Fusion X Y (BicolouredNet.identity A).stretched) :=
  FieldTheoryResults.ConformalNets.nonempty_zigzagFusion hA hr hs hass tX tY

/-- The two-point net acting on the scalars by its first coordinate does not make the trivial net
and the two-point net dual to each other. -/
theorem not_isDuality_coordinate :
    ¬ Net.IsDuality (unitLeft twoPointNet) (unitRight twoPointNet)
      FurtherNotions.ConformalNets.Coordinate.toLine FurtherNotions.ConformalNets.Coordinate.fromLine :=
  fun h => FurtherNotions.ConformalNets.Coordinate.not_satisfiesZigzag' h.2.1

/-- Nor does it with the two nets exchanged. -/
theorem not_isDuality_coordinate' :
    ¬ Net.IsDuality (unitRight twoPointNet) (unitLeft twoPointNet)
      FurtherNotions.ConformalNets.Coordinate.toLine FurtherNotions.ConformalNets.Coordinate.fromLine :=
  fun h => FurtherNotions.ConformalNets.Coordinate.not_satisfiesZigzag h.1

section Kernels

open BiInterval HilbertTensor FieldTheoryResults.ConformalNets

variable {A' B' C P Q T : Net}

/-- The white maps of a tensor product of defects are injective if those of both factors are. -/
theorem tensor_white_injective {τ : Net.TensorProduct A A' P} {σ : Net.TensorProduct B B' Q}
    {D : BicolouredNet A B} {E : BicolouredNet A' B'} {F : BicolouredNet P Q}
    (t : BicolouredNet.TensorProduct τ σ D E F) {K : Interval} {I : BiInterval} (g : WhiteEmb K I)
    (hD : Function.Injective (D.white g)) (hE : Function.Injective (E.white g)) :
    Function.Injective (F.white g) := by
  obtain ⟨Φ, hΦ, hi, hl, hr⟩ := (D.white_oriented g).exists_tensor (E.white_oriented g) hD hE
  have key := τ.hom_ext
    ((IsOrientedHom.of_hom (M := F.alg I) (N := tensorAlg (D.alg I) (E.alg I)) (t.iso I)).comp
      (F.white_oriented g) (r := g.IsPreserving) (by rw [true_iff]))
    (hΦ.comp (IsOrientedHom.of_hom (N := tensorAlg (A.alg K) (A'.alg K)) (τ.iso K))
      (by rw [iff_true]))
    (fun z x hz => ((t.white_left g z x hz).trans (hl x).symm).trans (congrArg Φ hz).symm)
    fun z y hz => ((t.white_right g z y hz).trans (hr y).symm).trans (congrArg Φ hz).symm
  exact fun x y hxy => (τ.bijective K).1 (hi (((LinearMap.congr_fun key x).symm.trans
    (congrArg (t.iso I) hxy)).trans (LinearMap.congr_fun key y)))

/-- The black maps of a tensor product of defects are injective if those of both factors are. -/
theorem tensor_black_injective {τ : Net.TensorProduct A A' P} {σ : Net.TensorProduct B B' Q}
    {D : BicolouredNet A B} {E : BicolouredNet A' B'} {F : BicolouredNet P Q}
    (t : BicolouredNet.TensorProduct τ σ D E F) {K : Interval} {I : BiInterval} (g : BlackEmb K I)
    (hD : Function.Injective (D.black g)) (hE : Function.Injective (E.black g)) :
    Function.Injective (F.black g) := by
  obtain ⟨Φ, hΦ, hi, hl, hr⟩ := (D.black_oriented g).exists_tensor (E.black_oriented g) hD hE
  have key := σ.hom_ext
    ((IsOrientedHom.of_hom (M := F.alg I) (N := tensorAlg (D.alg I) (E.alg I)) (t.iso I)).comp
      (F.black_oriented g) (r := g.IsPreserving) (by rw [true_iff]))
    (hΦ.comp (IsOrientedHom.of_hom (N := tensorAlg (B.alg K) (B'.alg K)) (σ.iso K))
      (by rw [iff_true]))
    (fun z x hz => ((t.black_left g z x hz).trans (hl x).symm).trans (congrArg Φ hz).symm)
    fun z y hz => ((t.black_right g z y hz).trans (hr y).symm).trans (congrArg Φ hz).symm
  exact fun x y hxy => (σ.bijective K).1 (hi (((LinearMap.congr_fun key x).symm.trans
    (congrArg (t.iso I) hxy)).trans (LinearMap.congr_fun key y)))

/-- A projection that commutes with both factors of a tensor product of nets is central. -/
theorem commute_of_factors (τ : Net.TensorProduct A B T) {I : Interval} {p : (T.alg I).Elements}
    (hp : IsStarProjection p) (h₁ : ∀ x, Commute p (τ.first I x))
    (h₂ : ∀ y, Commute p (τ.second I y)) (z : (T.alg I).Elements) : Commute p z :=
  Subtype.ext (τ.commute_of_factors I (T.alg I).alg.toStarSubalgebra.subtype (isNormalMap_subtype _)
    (S := {p.1}) (by rintro _ rfl; exact congrArg Subtype.val hp.isSelfAdjoint.star_eq)
    (by rintro x _ rfl; exact congrArg Subtype.val (h₁ x).eq)
    (by rintro y _ rfl; exact congrArg Subtype.val (h₂ y).eq) z _ rfl).eq

/-- Compatible central projections of the first factor, in a tensor product of nets. -/
def centralFirst (τ : Net.TensorProduct A B T) (p : Net.CentralFamily A) : Net.CentralFamily T where
  proj I := τ.first I (p.proj I)
  commute I := commute_of_factors τ ((p.isStarProjection I).map (τ.first I).toStarAlgHom)
    (fun x => (p.commute I x).map (τ.first I).toStarAlgHom) (τ.commute_first_second I _)
  isStarProjection I := (p.isStarProjection I).map (τ.first I).toStarAlgHom
  map_proj f := (τ.map_first f _).trans (congrArg _ (p.map_proj f))

/-- Compatible central projections of the second factor, in a tensor product of nets. -/
def centralSecond (τ : Net.TensorProduct A B T) (q : Net.CentralFamily B) :
    Net.CentralFamily T where
  proj I := τ.second I (q.proj I)
  commute I := commute_of_factors τ ((q.isStarProjection I).map (τ.second I).toStarAlgHom)
    (fun x => (τ.commute_first_second I x _).symm)
    fun y => (q.commute I y).map (τ.second I).toStarAlgHom
  isStarProjection I := (q.isStarProjection I).map (τ.second I).toStarAlgHom
  map_proj f := (τ.map_second f _).trans (congrArg _ (q.map_proj f))

/-- The complements of compatible central projections. -/
def complement (p : Net.CentralFamily A) : Net.CentralFamily A where
  proj I := 1 - p.proj I
  commute I x := (Commute.one_left x).sub_left (p.commute I x)
  isStarProjection I := (p.isStarProjection I).one_sub
  map_proj f := (map_sub _ _ _).trans (congrArg₂ (· - ·) (A.map_one f) (p.map_proj f))

/-- A product of elements of the two factors vanishes only if one of them does. -/
theorem eq_zero_or_eq_zero_of_mul {M N : VonNeumannAlgCat.{0}} {x : M.Elements} {y : N.Elements}
    (h : leftFactor N.alg x * rightFactor M.alg y = 0) : x = 0 ∨ y = 0 := by
  have h' : ∀ u v, ‖x.1 u‖ * ‖y.1 v‖ = 0 := fun u v => by
    rw [← norm_tensorVector, ← leftAmp_tensorVector, ← rightAmp_tensorVector]
    exact norm_eq_zero.2 (congrArg (fun T => T.1 (tensorVector u v)) h)
  refine or_iff_not_imp_left.2 fun hx => Subtype.ext (ContinuousLinearMap.ext fun v => ?_)
  obtain ⟨u, hu⟩ := not_forall.1 fun h => hx (Subtype.ext (ContinuousLinearMap.ext h))
  exact norm_eq_zero.1 ((mul_eq_zero.1 (h' u v)).resolve_left (mt norm_eq_zero.1 hu))

/-- On the black half of a sector all intervals act alike on a compatible family. -/
theorem black_proj {D E : BicolouredNet A B} (H : Sector D E) (P : Net.CentralFamily B)
    {J K : Interval} (hJ : J.IsBlack) (hK : K.IsBlack) :
    H.black J hJ (P.proj J) = H.black K hK (P.proj K) := by
  let L : Interval := ⟨min J.lo K.lo, max J.hi K.hi, (min_le_left _ _).trans_lt
    (J.lt.trans_le (le_max_left _ _))⟩
  have hL : L.IsBlack := ⟨lt_min hJ.1 hK.1, max_lt hJ.2 hK.2⟩
  exact (H.black_incl hJ hL (min_le_left _ _) (le_max_left _ _) _).symm.trans
    ((congrArg (H.black L hL) ((P.map_proj _).trans (P.map_proj _).symm)).trans
      (H.black_incl hK hL (min_le_right _ _) (le_max_right _ _) _))

/-- On the white half of a sector all intervals act alike on a compatible family. -/
theorem white_proj {D E : BicolouredNet A B} (H : Sector D E) (P : Net.CentralFamily A)
    {J K : Interval} (hJ : J.IsWhite) (hK : K.IsWhite) :
    H.white J hJ (P.proj J) = H.white K hK (P.proj K) := by
  let L : Interval := ⟨min J.lo K.lo, max J.hi K.hi, (min_le_left _ _).trans_lt
    (J.lt.trans_le (le_max_left _ _))⟩
  have hL : L.IsWhite := ⟨lt_min hJ.1 hK.1, max_lt hJ.2 hK.2⟩
  exact (H.white_incl hJ hL (min_le_left _ _) (le_max_left _ _) _).symm.trans
    ((congrArg (H.white L hL) ((P.map_proj _).trans (P.map_proj _).symm)).trans
      (H.white_incl hK hL (min_le_right _ _) (le_max_right _ _) _))

/-- A black interval at the end of the first part of the standard interval. -/
def blackEnd : BlackEmb ⟨1 / 6, 1 / 3, by norm_num⟩ standard.leftPart :=
  BlackEmb.incl (by norm_num) (by norm_num [BiInterval.standard, leftPart])

/-- A white interval at the end of the second part of the standard interval. -/
def whiteEnd : WhiteEmb ⟨-(1 / 3), -(1 / 6), by norm_num⟩ standard.rightPart :=
  WhiteEmb.incl (by norm_num [BiInterval.standard, rightPart]) (by norm_num)

/-- **In a fusion of defects a compatible family of the middle net acts through the first defect as
through the second.** -/
theorem left_proj_eq_right_proj {D : BicolouredNet A B} {E : BicolouredNet B C}
    {F : BicolouredNet A C} (φ : BicolouredNet.Fusion D E F) (P : Net.CentralFamily B) :
    φ.left standard (D.black blackEnd (P.proj _)) =
      φ.right standard (E.white whiteEnd (P.proj _)) := by
  obtain ⟨H, K, -, -, G, π, hπ, -, hl, hr⟩ := φ.realised
  refine hπ (G.product.ext_tmul fun ξ η => ?_)
  let n := P.proj gluingInterval
  have hn : (G.std.right n).unop = G.std.rep n :=
    G.std.right_of_mem_center n (mem_commutant_iff.2 fun g hg => congrArg Subtype.val
      (P.commute gluingInterval ⟨g, hg⟩).eq.symm)
  have hmem : ξ.1 ∘L G.std.rep n ∈ G.std.boundedVectors H.firstBimodule := fun y => by
    rw [← hn, ξ.2 n, ContinuousLinearMap.comp_assoc, ξ.2 y, ← ContinuousLinearMap.comp_assoc,
      ← ContinuousLinearMap.comp_assoc]
    refine congrArg (· ∘L (ξ.1 : G.std.space →L[ℂ] H.space)) ?_
    exact congrArg MulOpposite.unop ((map_mul H.firstBimodule.right y n).symm.trans
      ((congrArg H.firstBimodule.right (P.commute gluingInterval y).eq.symm).trans
        (map_mul H.firstBimodule.right n y)))
  have h₁ : H.upper _ isUpper_leftPart (D.black blackEnd (P.proj _)) =
      (H.firstBimodule.right n).unop :=
    (H.upper_black (J := ⟨1 / 6, 1 / 3, by norm_num⟩) ⟨by norm_num, by norm_num⟩ isUpper_leftPart
      _ _).trans ((black_proj H P _ isBlack_gluingBlack).trans
        (congrArg (H.black _ isBlack_gluingBlack) (P.map_proj toGluingBlack).symm))
  have h₂ : K.upper _ isUpper_rightPart (E.white whiteEnd (P.proj _)) =
      K.secondBimodule.left n :=
    (K.upper_white (J := ⟨-(1 / 3), -(1 / 6), by norm_num⟩) ⟨by norm_num, by norm_num⟩
      isUpper_rightPart _ _).trans ((white_proj K P _ isWhite_gluingWhite).trans
        (congrArg (K.white _ isWhite_gluingWhite) (P.map_proj toGluingWhite).symm))
  refine (hl _ ξ ⟨_, hmem⟩ η ?_).trans ((G.product.tmul_balanced ξ ⟨_, hmem⟩ n η rfl).trans ?_)
  · exact (congrArg (ξ.1 ∘L ·) hn.symm).trans ((ξ.2 n).trans
      (congrArg (· ∘L (ξ.1 : G.std.space →L[ℂ] H.space)) h₁.symm))
  · exact ((hr _ ξ η).trans (congrArg (fun S : K.space →L[ℂ] K.space => G.product.tmul ξ (S η))
      h₂)).symm

/-- An invertible sector is faithful on the upper half. -/
theorem eq_zero_of_left_eq_zero {D E : BicolouredNet A B} {H : Sector D E} (h : H.IsInvertible)
    {x : (D.alg standard).Elements} (hx : H.toBimodule.left x = 0) : x = 0 := by
  obtain ⟨K, V, -, ⟨hV, hVv⟩, -⟩ := h
  exact hVv.left_injective ((hV.left_eq_zero_of_left hx).trans (map_zero _).symm)

/-- An invertible sector is faithful on the centre of the lower half. -/
theorem eq_zero_of_right_eq_zero {D E : BicolouredNet A B} {H : Sector D E} (h : H.IsInvertible)
    {y : (E.alg standard).Elements} (hy : ∀ z, Commute y z)
    (h₀ : (H.toBimodule.right y).unop = 0) : y = 0 := by
  obtain ⟨K, -, W, -, hW, hWv⟩ := h
  refine hWv.left_injective ((hWv.right_eq_left hy).symm.trans ((hW.right_eq_zero (n := 0)
    (fun _ => Commute.zero_left _) ?_ (h₀.trans (map_zero _).symm)).trans (map_zero _).symm))
  exact congrArg MulOpposite.unop (map_zero K.toBimodule.right)

/-- **A fusion is faithful for the first defect** if the white maps of the second one are injective
and the middle net is a tensor product of conformal nets. -/
theorem left_injective_of_white {D : BicolouredNet A T} {E : BicolouredNet T B}
    {F : BicolouredNet A B} (φ : BicolouredNet.Fusion D E F) {M N : Net}
    (τ : Net.TensorProduct M N T) (hM : M.IsConformal) (hN : N.IsConformal)
    (h : ∀ {J : Interval} {I : BiInterval} (g : WhiteEmb J I), Function.Injective (E.white g)) :
    Function.Injective (φ.left standard).toStarAlgHom := by
  obtain ⟨H, K, hH, hK, G, π, -, -, hl, -⟩ := φ.realised
  have hw : Function.Injective (K.white _ isWhite_gluingWhite) := by
    obtain ⟨f, hf, hfd, hfp, ε, hε, hfix⟩ := Interval.Emb.exists_moving_fun
      (a := -(11 / 6)) (b := -(1 / 6)) (p := -5 / 3) (q := -1) ⟨by norm_num, by norm_num⟩
      ⟨by norm_num, by norm_num⟩
    have hmono : StrictMono f := strictMono_of_deriv_pos hfd
    have hlo : f (-(11 / 6)) = -(11 / 6) := hfix _ (.inl (by linarith))
    have hhi : f (-(1 / 6)) = -(1 / 6) := hfix _ (.inr (by linarith))
    let L : Interval := ⟨-(11 / 6), -(1 / 6), by norm_num⟩
    let W : Interval := ⟨-1, -(1 / 6), by norm_num⟩
    have hL : L.IsWhite := ⟨by norm_num [L], by norm_num [L]⟩
    have hW : W.IsWhite := ⟨by norm_num [W], by norm_num [W]⟩
    have hm : ∀ t ∈ L.carrier, f t ∈ L.carrier := fun t ht =>
      ⟨hlo.ge.trans (hmono.monotone ht.1), (hmono.monotone ht.2).trans_eq hhi⟩
    have hm' : ∀ t ∈ gluingWhite.carrier, f t ∈ W.carrier := fun t ht =>
      ⟨hfp.ge.trans (hmono.monotone ht.1), (hmono.monotone (ht.2.trans
        (by norm_num [gluingWhite]))).trans_eq hhi⟩
    let g : Interval.Emb L L := Interval.Emb.ofFun f hf (fun t _ => (hfd t).ne') hm
    let g' : Interval.Emb gluingWhite W := Interval.Emb.ofFun f hf (fun t _ => (hfd t).ne') hm'
    have hr : g.range = L.carrier := by
      refine Set.Subset.antisymm (by rintro _ ⟨x, rfl⟩; exact (g x).2) fun y hy => ?_
      obtain ⟨x, hx, rfl⟩ := intermediate_value_Icc L.lt.le hf.continuous.continuousOn
        (show y ∈ Set.Icc (f _) (f _) by rw [hlo, hhi]; exact hy)
      exact ⟨⟨x, hx⟩, rfl⟩
    obtain ⟨u, -, hu⟩ := τ.innerCovariance hM hN g hr
      ⟨ε, hε, fun x hx => Subtype.ext (hfix x (hx.imp le_of_lt le_of_lt))⟩
    have h₁ : L.lo ≤ gluingWhite.lo := by norm_num [L, gluingWhite]
    have h₂ : gluingWhite.hi ≤ L.hi := by norm_num [L, gluingWhite]
    have h₃ : L.lo ≤ W.lo := by norm_num [L, W]
    refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
    have e : K.white L hL (T.map (g.comp (Interval.Emb.incl h₁ h₂)) x) = 0 := by
      rw [T.map_comp, hu]
      refine (map_mul (K.white L hL) _ _).trans ?_
      rw [map_mul, K.white_incl isWhite_gluingWhite hL h₁ h₂, hx, mul_zero, zero_mul]
    have e' : K.white W hW (T.map g' x) = 0 := by
      rw [← K.white_incl hW hL h₃ le_rfl, ← T.map_comp]
      exact e
    have e'' : E.white (WhiteEmb.incl (J := W) (I := standard) le_rfl hW.2) (T.map g' x) = 0 :=
      hK.left_injective ((K.upper_white hW isUpper_standard le_rfl _).trans
        (e'.trans (map_zero _).symm))
    exact T.map_injective g' (h _ (e''.trans ((map_zero _).symm.trans
      (congrArg _ (map_zero _).symm))))
  have hY : Function.Injective K.secondBimodule.left := hw.comp (T.map_injective _)
  intro x y hxy
  have hx := eq_mapFirst_of_actsOnFirst G (upper_leftPart_comp_right H isUpper_standard x) (hl x)
  have hy := eq_mapFirst_of_actsOnFirst G (upper_leftPart_comp_right H isUpper_standard y) (hl y)
  have hu := G.product.mapFirst_injective G.product hY
    (hx.symm.trans ((congrArg π hxy).trans hy))
  refine D.map_injective (Emb.incl (I := standard.leftPart) (J := standard) le_rfl
    (show (1 / 3 : ℝ) ≤ 1 by norm_num)) (hH.left_injective ?_)
  exact (H.upper_incl _ isUpper_standard _ _ x).trans
    (hu.trans (H.upper_incl _ isUpper_standard _ _ y).symm)

/-- **A net with a dual whose counit and unit have no kernels on intervals of one colour is no
proper direct sum**: compatible central projections are all zero or all one. -/
theorem proj_eq_zero_or_one_of_isDuality {AB BA : Net} {τ : Net.TensorProduct A B AB}
    {σ : Net.TensorProduct B A BA} {r : BicolouredNet AB Net.trivial}
    {s : BicolouredNet Net.trivial BA} (h : Net.IsDuality τ σ r s) (hA : A.IsConformal)
    (hAB : AB.IsConformal)
    (hr : ∀ {K : Interval} {I : BiInterval} (g : WhiteEmb K I), Function.Injective (r.white g))
    (hs : ∀ {K : Interval} {I : BiInterval} (g : BlackEmb K I), Function.Injective (s.black g))
    (P : Net.CentralFamily A) : (∀ I, P.proj I = 0) ∨ ∀ I, P.proj I = 1 := by
  obtain ⟨⟨ABA, uR, uL, firstTwo, lastTwo, X, Y, tX, tY, F, φ, H, huR, huL, hassoc, -, hH⟩, -⟩ := h
  let q := complement P
  let Q := centralFirst lastTwo P
  let Q' := centralSecond firstTwo q
  have e₁ : F.white sampleWhite (P.proj _) = φ.left standard (X.black blackEnd (Q.proj _)) :=
    (FusionAxioms.white_eq φ sampleWhite _).trans (congrArg (φ.left standard) ((tX.bijective _).1
      ((tX.white_left _ _ _ (huR _ _)).trans ((congrArg (leftFactor _)
        ((P.map_proj _).trans (P.map_proj _).symm)).trans
          (tX.black_left blackEnd _ _ (lastTwo.iso_first _ _)).symm))))
  have e₂ : F.black sampleBlack (q.proj _) = φ.left standard (X.black blackEnd (Q'.proj _)) :=
    (FusionAxioms.black_eq φ sampleBlack _).trans ((congrArg (φ.right standard) ((tY.bijective _).1
      ((tY.black_right _ _ _ (huL _ _)).trans ((congrArg (rightFactor _)
        ((q.map_proj _).trans (q.map_proj _).symm)).trans
          (tY.white_right whiteEnd _ _ (firstTwo.iso_second _ _)).symm)))).trans
            (left_proj_eq_right_proj φ Q').symm)
  have e₃ : H.upper _ isUpper_standard (F.white sampleWhite (P.proj _)) =
      H.lower _ isLower_standard_reverse (P.proj standard.reverse.oriented) :=
    (H.upper_white (J := ⟨-1, -1 / 2, by norm_num⟩) ⟨by norm_num, by norm_num⟩ isUpper_standard
      _ _).trans ((white_proj H P _ (K := ⟨-3 / 2, -1, by norm_num⟩)
        ⟨by norm_num, by norm_num⟩).trans ((H.lower_white _ isLower_standard_reverse
          (by norm_num [BiInterval.standard, reverse]) _).symm.trans
            (congrArg (H.lower _ isLower_standard_reverse) (P.map_proj _))))
  have e₄ : H.upper _ isUpper_standard (F.black sampleBlack (q.proj _)) =
      H.lower _ isLower_standard_reverse (q.proj standard.reverse.oriented) :=
    (H.upper_black (J := ⟨1 / 2, 1, by norm_num⟩) ⟨by norm_num, by norm_num⟩ isUpper_standard
      _ _).trans ((black_proj H q _ (K := ⟨1, 3 / 2, by norm_num⟩)
        ⟨by norm_num, by norm_num⟩).trans ((H.lower_black _ isLower_standard_reverse
          (by norm_num [BiInterval.standard, reverse]) _).symm.trans
            (congrArg (H.lower _ isLower_standard_reverse) (q.map_proj _))))
  have e₅ : F.white sampleWhite (P.proj _) * F.black sampleBlack (q.proj _) = 0 :=
    eq_zero_of_left_eq_zero hH ((map_mul _ _ _).trans ((congrArg₂ (· * ·) e₃ e₄).trans
      ((map_mul _ _ _).symm.trans ((congrArg _
        (P.isStarProjection _).isIdempotentElem.mul_one_sub_self).trans (map_zero _)))))
  have e₆ : X.black blackEnd (Q.proj _) * X.black blackEnd (Q'.proj _) = 0 :=
    left_injective_of_white φ firstTwo hAB hA
      (fun g => tensor_white_injective tY g (hr g) (A.map_injective _))
      ((map_mul (φ.left standard).toStarAlgHom _ _).trans ((congrArg₂ (· * ·) e₁.symm e₂.symm).trans
        (e₅.trans (map_zero (φ.left standard).toStarAlgHom).symm)))
  let J : Interval := ⟨1 / 6, 1 / 3, by norm_num⟩
  have e₇ : Q.proj J * Q'.proj J = 0 := by
    refine tensor_black_injective tX blackEnd (A.map_injective _) (hs _)
      (Eq.trans ?_ (e₆.trans (map_zero (X.black blackEnd)).symm))
    by_cases hp : blackEnd.IsPreserving
    · exact (X.black_oriented blackEnd).map_mul hp _ _
    · exact (congrArg _ (Q.commute _ _).eq).trans ((X.black_oriented blackEnd).map_mul_rev hp _ _)
  have hb := (hassoc J).2.2 _ _ _ (firstTwo.iso_second J (q.proj J)) (σ.iso_second J (q.proj J))
  have e₈ := (congrArg₂ (· * ·) (lastTwo.iso_first J (P.proj J)).symm hb.symm).trans
    ((map_mul (lastTwo.iso J).toStarAlgHom _ _).symm.trans
      ((congrArg (lastTwo.iso J).toStarAlgHom e₇).trans (map_zero (lastTwo.iso J).toStarAlgHom)))
  refine (eq_zero_or_eq_zero_of_mul e₈).imp (fun h I => ?_) fun h I => ?_
  · exact (P.map_proj (Interval.affine J I)).symm.trans ((congrArg _ h).trans (map_zero _))
  · have h₀ : Q'.proj J = 0 := (lastTwo.bijective J).1 (hb.trans ((congrArg (rightFactor _) h).trans
      ((map_zero (rightFactorHom (A.alg J).alg (BA.alg J).alg).toStarAlgHom).trans
        (map_zero (lastTwo.iso J).toStarAlgHom).symm)))
    have h₁ : F.black sampleBlack (q.proj _) = 0 := e₂.trans ((congrArg (φ.left standard)
      ((congrArg (X.black blackEnd) h₀).trans (map_zero _))).trans
        (map_zero (φ.left standard).toStarAlgHom))
    have h₂ : q.proj standard.oriented = 0 := eq_zero_of_right_eq_zero hH (q.commute _)
      ((congrArg (H.lower _ isLower_standard_reverse) (q.map_proj _)).trans
        (e₄.symm.trans ((congrArg _ h₁).trans (map_zero _))))
    exact (P.map_proj (Interval.affine standard.oriented I)).symm.trans
      ((congrArg _ (sub_eq_zero.1 h₂).symm).trans (A.map_one _))

/-- So the net of two points has no such dual. -/
theorem not_injective_of_isDuality_twoPointNet {B T T' : Net}
    {τ : Net.TensorProduct twoPointNet B T} {σ : Net.TensorProduct B twoPointNet T'}
    {r : BicolouredNet T Net.trivial} {s : BicolouredNet Net.trivial T'}
    (h : Net.IsDuality τ σ r s) (hT : T.IsConformal) :
    ¬ ((∀ {K : Interval} {I : BiInterval} (g : WhiteEmb K I), Function.Injective (r.white g)) ∧
      ∀ {K : Interval} {I : BiInterval} (g : BlackEmb K I), Function.Injective (s.black g)) := by
  rintro ⟨hr, hs⟩
  rcases proj_eq_zero_or_one_of_isDuality h SmallExamples.isConformal_twoPointNet hT hr hs
    FurtherNotions.ConformalNets.firstPoint with h | h
  · have h' : Plane.first = 0 := congrArg Subtype.val (h gluingInterval)
    simpa [Plane.first] using congrArg (fun x => Plane.mat x 0 0) h'
  · have h' : Plane.first = 1 := congrArg Subtype.val (h gluingInterval)
    simpa [Plane.first] using congrArg (fun x => Plane.mat x 1 1) h'

end Kernels

end ConformalNet.DualTests

end
