/-
Tests for tensor products of sectors and of intertwiners.
-/
import Canon.ConformalNet.SectorTensor
import Canon.Lemmas.ConformalNet.LineTensor
import Canon.Lemmas.ConformalNet.Dual.SectorTensor
import Canon.Lemmas.FurtherNotions.ConformalNets.ConstantNet
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorTensorLaws

/-!
# Tests for tensor products of sectors

* Any two sectors have a tensor product, and the line is a unit for it.
* `ℂ²` with either half read through the exchange of its coordinates is no tensor product of
  `ℂ²` and the line, on either side.
* The conditions on white and on black intervals follow from the other two, and all four together
  fix the tensor product up to a unitary that intertwines every action.
* For functions on pairs of points, white intervals acting through the first point and black ones
  through the second, `ℓ²(W)` and `ℓ²(W')` have the product `ℓ²(W × W')`; the white intervals of a
  product of two lines tell the first points of both and the black ones the second.
* Any two intertwiners have a tensor product, and only one; it contains the identities and
  respects composition. The scalars `a` and `b` have the product `a b`.
-/

noncomputable section

namespace ConformalNet.SectorTensorTests

open VonNeumannAlgebra VonNeumannAlgebra.HilbertTensor VonNeumannAlgebra.ScalarBimodule
  TensorUnit LineTensor ZeroDefect FurtherNotions.ConformalNets

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar nontrivial_scalarAlgebra

/-- Any two sectors have a tensor product. -/
theorem exists_tensor {A A' B B' P Q : Net} {τ : Net.TensorProduct A A' P}
    {σ : Net.TensorProduct B B' Q} {D E : BicolouredNet A B} {D' E' : BicolouredNet A' B'}
    {F G : BicolouredNet P Q} (φ : BicolouredNet.TensorProduct τ σ D D' F)
    (ψ : BicolouredNet.TensorProduct τ σ E E' G) (H : Sector D E) (K : Sector D' E') :
    ∃ (L : Sector F G) (U : L.space ≃ₗᵢ[ℂ] HilbertTensor H.space K.space),
      Sector.IsTensor φ ψ H K L U :=
  Sector.exists_tensorProduct φ ψ H K

/-- The line is a unit: every sector is its tensor product with the line. -/
theorem isTensor_line {A B : Net} {D E : BicolouredNet A B} (H : Sector D E) :
    Sector.IsTensor (defectUnitRight D) (defectUnitRight E) H lineSector₀ H
      (lineIso H.space) :=
  ⟨fun J h _ v => lineIso_rep (H.white J h) v, fun J h _ v => lineIso_rep (H.black J h) v,
    fun I h _ v => lineIso_rep (H.upper I h) v, fun I h _ v => lineIso_rep (H.lower I h) v⟩

/-- It is a unit on the other side too. -/
theorem isTensor_line_left (a b : Bool) :
    Sector.IsTensor twoPointUnitLeft twoPointUnitLeft lineSector₀ (planeSector a b)
      (planeSector a b) (lineIso' Plane.Space) :=
  ⟨fun J h _ v => lineIso'_rep ((planeSector a b).white J h) v,
    fun J h _ v => lineIso'_rep ((planeSector a b).black J h) v,
    fun I h _ v => lineIso'_rep ((planeSector a b).upper I h) v,
    fun I h _ v => lineIso'_rep ((planeSector a b).lower I h) v⟩

/-- The exchange moves a diagonal operator. -/
theorem plane_ne : plane true Exchange.firstElement ≠ plane false Exchange.firstElement :=
  fun h => Exchange.diagPower_firstElement_ne (Subtype.ext h)

/-- With the lower half exchanged, `ℂ²` is no product of `ℂ²` with the line. -/
theorem not_isTensor_lowerTwist (U : Plane.Space ≃ₗᵢ[ℂ] HilbertTensor Plane.Space ℂ) :
    ¬ Sector.IsTensor (defectUnitRight twoPoint) (defectUnitRight twoPoint)
      (planeSector false false) lineSector₀ (planeSector false true) U := fun h => by
  refine plane_ne (ContinuousLinearMap.ext fun v => U.injective ?_)
  exact ((h.2.2.2 _ BiInterval.isLower_standard_reverse Exchange.firstElement v).1 _ rfl).trans
    ((h.2.2.1 _ BiInterval.isUpper_standard Exchange.firstElement v).1 _ rfl).symm

/-- With the upper half exchanged, it is none either. -/
theorem not_isTensor_upperTwist (U : Plane.Space ≃ₗᵢ[ℂ] HilbertTensor Plane.Space ℂ) :
    ¬ Sector.IsTensor (defectUnitRight twoPoint) (defectUnitRight twoPoint)
      (planeSector false false) lineSector₀ (planeSector true false) U := fun h => by
  refine plane_ne (ContinuousLinearMap.ext fun v => U.injective ?_)
  exact ((h.2.2.1 _ BiInterval.isUpper_standard Exchange.firstElement v).1 _ rfl).trans
    ((h.2.2.2 _ BiInterval.isLower_standard_reverse Exchange.firstElement v).1 _ rfl).symm

/-- With the upper half exchanged, `ℂ²` is no product of the line with `ℂ²`. -/
theorem not_isTensor_upperTwist_left
    (U : Plane.Space ≃ₗᵢ[ℂ] HilbertTensor ℂ Plane.Space) :
    ¬ Sector.IsTensor twoPointUnitLeft twoPointUnitLeft lineSector₀ (planeSector false false)
      (planeSector true false) U := fun h => by
  refine plane_ne (ContinuousLinearMap.ext fun v => U.injective ?_)
  exact ((h.2.2.1 _ BiInterval.isUpper_standard Exchange.firstElement v).2 _ rfl).trans
    ((h.2.2.2 _ BiInterval.isLower_standard_reverse Exchange.firstElement v).2 _ rfl).symm

/-- What intertwines the actions of both factors intertwines the actions of an algebra identified
with their tensor product. -/
theorem intertwine_of_factors {R M N : VonNeumannAlgCat.{0}} {X Y : Type} [NormedAddCommGroup X]
    [InnerProductSpace ℂ X] [CompleteSpace X] [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    [CompleteSpace Y] (e : NormalStarAlgHom R.alg (spatialTensor M.alg N.alg))
    (he : Function.Bijective e.toStarAlgHom) (f : R.Elements →⋆ₐ[ℂ] (X →L[ℂ] X))
    (g : R.Elements →⋆ₐ[ℂ] (Y →L[ℂ] Y)) (hf : IsNormalMap fun z => f z)
    (hg : IsNormalMap fun z => g z) (V : X ≃ₗᵢ[ℂ] Y)
    (hl : ∀ z x v, e z = leftFactor _ x → V (f z v) = g z (V v))
    (hr : ∀ z y v, e z = rightFactor _ y → V (f z v) = g z (V v)) (z : R.Elements) (v : X) :
    V (f z v) = g z (V v) := by
  obtain ⟨ι, hι, hι'⟩ := e.exists_inverse he
  have hforth : ∀ w, e (ι w) = w := fun w => congrArg (fun f => f w) hι'
  have h := IsNormalMap.comp_eq_comp_of_generators (Q := spatialTensor M.alg N.alg) le_rfl
    (f.comp ι.toStarAlgHom) (g.comp ι.toStarAlgHom) (hf.comp ι) (hg.comp ι)
    V.toLinearIsometry.toContinuousLinearMap (by
      rintro _ (⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩)
      · refine ⟨leftFactor _ ⟨x, hx⟩, rfl,
          ContinuousLinearMap.ext fun v => hl _ ⟨x, hx⟩ v (hforth _), ?_⟩
        rw [star_leftFactor]
        exact ContinuousLinearMap.ext fun v => hl _ _ v (hforth _)
      · refine ⟨rightFactor _ ⟨y, hy⟩, rfl,
          ContinuousLinearMap.ext fun v => hr _ ⟨y, hy⟩ v (hforth _), ?_⟩
        rw [star_rightFactor]
        exact ContinuousLinearMap.ext fun v => hr _ _ v (hforth _)) (e z)
  have hz : ι (e z) = z := congrArg (fun f => f z) hι
  have h' := DFunLike.congr_fun h v
  change V (f (ι (e z)) v) = g (ι (e z)) (V v) at h'
  rwa [hz] at h'

section Around

variable {A A' B B' P Q : Net} {τ : Net.TensorProduct A A' P} {σ : Net.TensorProduct B B' Q}
  {D E : BicolouredNet A B} {D' E' : BicolouredNet A' B'} {F G : BicolouredNet P Q}
  {φ : BicolouredNet.TensorProduct τ σ D D' F} {ψ : BicolouredNet.TensorProduct τ σ E E' G}
  {H : Sector D E} {K : Sector D' E'} {L L' : Sector F G}
  {U : L.space ≃ₗᵢ[ℂ] HilbertTensor H.space K.space}
  {U' : L'.space ≃ₗᵢ[ℂ] HilbertTensor H.space K.space}

/-- The interval around the upper defect point that starts with a given white one. -/
def aroundWhite (J : Interval) (h : J.IsWhite) : BiInterval :=
  ⟨⟨J.lo, 1, by linarith [J.lt, h.2]⟩, by linarith [J.lt, h.2], one_pos, true⟩

/-- The interval around the upper defect point that ends with a given black one. -/
def aroundBlack (J : Interval) (h : J.IsBlack) : BiInterval :=
  ⟨⟨-1, J.hi, by linarith [J.lt, h.1]⟩, by norm_num, by linarith [J.lt, h.1], true⟩

/-- **Intervals around the defect points suffice**: the conditions on white and on black intervals
follow from the one on intervals around the upper defect point, so leaving them out changes
nothing. -/
theorem isTensor_iff_around :
    Sector.IsTensor φ ψ H K L U ↔
      (∀ I h z v, (∀ x, φ.iso I z = leftFactor _ x →
          U (L.upper I h z v) = leftAmp (H.upper I h x) (U v)) ∧
        ∀ y, φ.iso I z = rightFactor _ y →
          U (L.upper I h z v) = rightAmp (K.upper I h y) (U v)) ∧
      ∀ I h z v, (∀ x, ψ.iso I z = leftFactor _ x →
          U (L.lower I h z v) = leftAmp (H.lower I h x) (U v)) ∧
        ∀ y, ψ.iso I z = rightFactor _ y →
          U (L.lower I h z v) = rightAmp (K.lower I h y) (U v) := by
  refine ⟨fun h => h.2.2, fun h => ⟨fun J hJ z v => ?_, fun J hJ z v => ?_, h⟩⟩
  · have hI : (aroundWhite J hJ).IsUpper := ⟨rfl, hJ.1, by norm_num [aroundWhite]⟩
    have e := L.upper_white hJ hI le_rfl z
    have k := h.1 _ hI (F.white (BiInterval.WhiteEmb.incl (le_refl J.lo) hJ.2) z) v
    refine ⟨fun x hx => ?_, fun y hy => ?_⟩
    · rw [← e, ← H.upper_white hJ hI le_rfl x]
      exact k.1 _ (φ.white_left _ z x hx)
    · rw [← e, ← K.upper_white hJ hI le_rfl y]
      exact k.2 _ (φ.white_right _ z y hy)
  · have hI : (aroundBlack J hJ).IsUpper := ⟨rfl, by norm_num [aroundBlack], hJ.2⟩
    have e := L.upper_black hJ hI le_rfl z
    have k := h.1 _ hI (F.black (BiInterval.BlackEmb.incl hJ.1 (le_refl J.hi)) z) v
    refine ⟨fun x hx => ?_, fun y hy => ?_⟩
    · rw [← e, ← H.upper_black hJ hI le_rfl x]
      exact k.1 _ (φ.black_left _ z x hx)
    · rw [← e, ← K.upper_black hJ hI le_rfl y]
      exact k.2 _ (φ.black_right _ z y hy)

/-- **The tensor product of two sectors is unique**: the identification of two of them intertwines
the actions of all white, black, upper and lower intervals. -/
theorem isTensor_unique (h : Sector.IsTensor φ ψ H K L U) (h' : Sector.IsTensor φ ψ H K L' U') :
    (∀ J hJ z v, U.trans U'.symm (L.white J hJ z v) = L'.white J hJ z (U.trans U'.symm v)) ∧
      (∀ J hJ z v, U.trans U'.symm (L.black J hJ z v) = L'.black J hJ z (U.trans U'.symm v)) ∧
      (∀ I hI z v, U.trans U'.symm (L.upper I hI z v) = L'.upper I hI z (U.trans U'.symm v)) ∧
      ∀ I hI z v, U.trans U'.symm (L.lower I hI z v) = L'.lower I hI z (U.trans U'.symm v) := by
  have key : ∀ {T : HilbertTensor H.space K.space →L[ℂ] HilbertTensor H.space K.space}
      {a : L.space →L[ℂ] L.space} {b : L'.space →L[ℂ] L'.space}, (∀ v, U (a v) = T (U v)) →
      (∀ v, U' (b v) = T (U' v)) → ∀ v, U.trans U'.symm (a v) = b (U.trans U'.symm v) := by
    intro T a b ha hb v
    refine U'.injective ?_
    rw [hb]
    simp only [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.apply_symm_apply, ha]
  refine ⟨fun J hJ => intertwine_of_factors _ (τ.bijective J) _ _ (L.white_normal J hJ)
      (L'.white_normal J hJ) _ (fun z x v hz => ?_) fun z y v hz => ?_,
    fun J hJ => intertwine_of_factors _ (σ.bijective J) _ _ (L.black_normal J hJ)
      (L'.black_normal J hJ) _ (fun z x v hz => ?_) fun z y v hz => ?_,
    fun I hI => intertwine_of_factors _ (φ.bijective I) _ _ (L.upper_normal I hI)
      (L'.upper_normal I hI) _ (fun z x v hz => ?_) fun z y v hz => ?_,
    fun I hI => intertwine_of_factors _ (ψ.bijective I) _ _ (L.lower_normal I hI)
      (L'.lower_normal I hI) _ (fun z x v hz => ?_) fun z y v hz => ?_⟩
  · exact key (fun v => (h.1 J hJ z v).1 x hz) (fun v => (h'.1 J hJ z v).1 x hz) v
  · exact key (fun v => (h.1 J hJ z v).2 y hz) (fun v => (h'.1 J hJ z v).2 y hz) v
  · exact key (fun v => (h.2.1 J hJ z v).1 x hz) (fun v => (h'.2.1 J hJ z v).1 x hz) v
  · exact key (fun v => (h.2.1 J hJ z v).2 y hz) (fun v => (h'.2.1 J hJ z v).2 y hz) v
  · exact key (fun v => (h.2.2.1 I hI z v).1 x hz) (fun v => (h'.2.2.1 I hI z v).1 x hz) v
  · exact key (fun v => (h.2.2.1 I hI z v).2 y hz) (fun v => (h'.2.2.1 I hI z v).2 y hz) v
  · exact key (fun v => (h.2.2.2 I hI z v).1 x hz) (fun v => (h'.2.2.2 I hI z v).1 x hz) v
  · exact key (fun v => (h.2.2.2 I hI z v).2 y hz) (fun v => (h'.2.2.2 I hI z v).2 y hz) v

end Around

section Functions

open GroupVonNeumann EllTwo

variable {W W' : Type} {M N : VonNeumannAlgCat.{0}}

/-- On `ℓ²(W × W')` a function of the first component acts on the first factor. -/
theorem splitting_left {χ : W → (M.Elements →⋆ₐ[ℂ] ℂ)} {ψ : W × W' → (N.Elements →⋆ₐ[ℂ] ℂ)}
    {x : M.Elements} {z : N.Elements} (h : ∀ w, ψ w z = χ w.1 x) (v : GroupL2 (W × W')) :
    (splitting (Equiv.refl (W × W'))).symm (multiply ψ z v) =
      leftAmp (multiply χ x) ((splitting (Equiv.refl _)).symm v) := by
  have e : (splitting (Equiv.refl (W × W'))).conjStarAlgEquiv (leftAmp (multiply χ x)) =
      multiply ψ z := ext_delta fun r => by
    rw [multiply_delta, LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,
      show (delta r : GroupL2 (W × W')) = _ from (pairing_delta (Equiv.refl _) r.1 r.2).symm,
      ← splitting_tensorVector, LinearIsometryEquiv.symm_apply_apply, leftAmp_tensorVector,
      multiply_delta, smul_tensorVector, map_smul, h]
  rw [← e, LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, LinearIsometryEquiv.symm_apply_apply]

/-- A function of the second component acts on the second factor. -/
theorem splitting_right {χ : W' → (M.Elements →⋆ₐ[ℂ] ℂ)} {ψ : W × W' → (N.Elements →⋆ₐ[ℂ] ℂ)}
    {y : M.Elements} {z : N.Elements} (h : ∀ w, ψ w z = χ w.2 y) (v : GroupL2 (W × W')) :
    (splitting (Equiv.refl (W × W'))).symm (multiply ψ z v) =
      rightAmp (multiply χ y) ((splitting (Equiv.refl _)).symm v) := by
  have e : (splitting (Equiv.refl (W × W'))).conjStarAlgEquiv (rightAmp (multiply χ y)) =
      multiply ψ z := ext_delta fun r => by
    rw [multiply_delta, LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,
      show (delta r : GroupL2 (W × W')) = _ from (pairing_delta (Equiv.refl _) r.1 r.2).symm,
      ← splitting_tensorVector, LinearIsometryEquiv.symm_apply_apply, rightAmp_tensorVector,
      multiply_delta, tensorVector_smul, map_smul, h]
  rw [← e, LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, LinearIsometryEquiv.symm_apply_apply]

/-- The functions on a set of pairs, between two copies of the net of functions on two points:
white intervals have the functions of the first point and black ones those of the second. -/
abbrev pairs : BicolouredNet (constantNet Bool) (constantNet Bool) :=
  functionDefect (fun r : Bool × Bool => constantPoint r.1) fun r => constantPoint r.2

/-- The same for two copies of everything. -/
abbrev quadruples : BicolouredNet (constantNet (Bool × Bool)) (constantNet (Bool × Bool)) :=
  functionDefect (fun r : (Bool × Bool) × (Bool × Bool) => constantPoint (r.1.1, r.2.1))
    fun r => constantPoint (r.1.2, r.2.2)

/-- Functions on pairs of points are the tensor product of functions on points. -/
def twoPoints : Net.TensorProduct (constantNet Bool) (constantNet Bool)
    (constantNet (Bool × Bool)) where
  iso _ := .ofEquiv (productEquiv Bool Bool).symm
  bijective _ := (productEquiv Bool Bool).symm.bijective
  map_left _ _ _ h := h
  map_right _ _ _ h := h

/-- The values of an element that corresponds to one of the first factor. -/
theorem value_of_left {ι κ : Type} [DecidableEq ι] [DecidableEq κ]
    {z : (SubsetNet.alg (ι × κ)).Elements} {x : (SubsetNet.alg ι).Elements}
    (h : (productEquiv ι κ).symm z = leftFactor _ x) (r : ι × κ) :
    SubsetNet.value r z = SubsetNet.value r.1 x := by
  rw [(productEquiv ι κ).symm_apply_eq.1 h, value_leftFactor]

/-- The values of an element that corresponds to one of the second factor. -/
theorem value_of_right {ι κ : Type} [DecidableEq ι] [DecidableEq κ]
    {z : (SubsetNet.alg (ι × κ)).Elements} {y : (SubsetNet.alg κ).Elements}
    (h : (productEquiv ι κ).symm z = rightFactor _ y) (r : ι × κ) :
    SubsetNet.value r z = SubsetNet.value r.2 y := by
  rw [(productEquiv ι κ).symm_apply_eq.1 h, value_rightFactor]

/-- An element with the values of one of the first factor corresponds to it. -/
theorem eq_left {ι κ : Type} [DecidableEq ι] [DecidableEq κ]
    {z : (SubsetNet.alg (ι × κ)).Elements} {x : (SubsetNet.alg ι).Elements}
    (h : ∀ r : ι × κ, SubsetNet.value r z = SubsetNet.value r.1 x) :
    (productEquiv ι κ).symm z = leftFactor _ x :=
  (productEquiv ι κ).symm_apply_eq.2 (isCoordinates_value.ext fun r =>
    (h r).trans (value_leftFactor x r).symm)

/-- An element with the values of one of the second factor corresponds to it. -/
theorem eq_right {ι κ : Type} [DecidableEq ι] [DecidableEq κ]
    {z : (SubsetNet.alg (ι × κ)).Elements} {y : (SubsetNet.alg κ).Elements}
    (h : ∀ r : ι × κ, SubsetNet.value r z = SubsetNet.value r.2 y) :
    (productEquiv ι κ).symm z = rightFactor _ y :=
  (productEquiv ι κ).symm_apply_eq.2 (isCoordinates_value.ext fun r =>
    (h r).trans (value_rightFactor y r).symm)

/-- The functions on quadruples are the tensor product of two copies of those on pairs. -/
def twoPairs : BicolouredNet.TensorProduct twoPoints twoPoints pairs pairs quadruples where
  iso _ := .ofEquiv (productEquiv (Bool × Bool) (Bool × Bool)).symm
  bijective _ := (productEquiv (Bool × Bool) (Bool × Bool)).symm.bijective
  map_left _ _ _ h := h
  map_right _ _ _ h := h
  white_left {K _} _ z x h := eq_left fun r => (value_restrict _ K z r).trans
    ((value_of_left h (r.1.1, r.2.1)).trans
      (value_restrict (fun r : Bool × Bool => constantPoint r.1) K x r.1).symm)
  white_right {K _} _ z y h := eq_right fun r => (value_restrict _ K z r).trans
    ((value_of_right h (r.1.1, r.2.1)).trans
      (value_restrict (fun r : Bool × Bool => constantPoint r.1) K y r.2).symm)
  black_left {K _} _ z x h := eq_left fun r => (value_restrict _ K z r).trans
    ((value_of_left h (r.1.2, r.2.2)).trans
      (value_restrict (fun r : Bool × Bool => constantPoint r.2) K x r.1).symm)
  black_right {K _} _ z y h := eq_right fun r => (value_restrict _ K z r).trans
    ((value_of_right h (r.1.2, r.2.2)).trans
      (value_restrict (fun r : Bool × Bool => constantPoint r.2) K y r.2).symm)

/-- A family of pairs gives a sector: white intervals multiply by the values at the first points,
black ones by those at the second. -/
def pairSector (p : W → Bool × Bool) : Sector pairs pairs :=
  pointSector (fun w => functionPoint _ _ (p w)) (fun w => functionPoint _ _ (p w)) (fun _ => rfl)
    fun _ => rfl

/-- A family of quadruples gives a sector in the same way. -/
def quadrupleSector (p : W → (Bool × Bool) × (Bool × Bool)) : Sector quadruples quadruples :=
  pointSector (fun w => functionPoint _ _ (p w)) (fun w => functionPoint _ _ (p w)) (fun _ => rfl)
    fun _ => rfl

/-- **Families of pairs multiply**: on `ℓ²(W × W')` every interval acts through both families. -/
theorem isTensor_pairSector (p : W → Bool × Bool) (q : W' → Bool × Bool) :
    Sector.IsTensor twoPairs twoPairs (pairSector p) (pairSector q)
      (quadrupleSector fun w : W × W' => (p w.1, q w.2)) (splitting (Equiv.refl _)).symm :=
  ⟨fun _ _ _ v =>
      ⟨fun _ h => splitting_left (fun w => value_of_left h ((p w.1).1, (q w.2).1)) v,
        fun _ h => splitting_right (fun w => value_of_right h ((p w.1).1, (q w.2).1)) v⟩,
    fun _ _ _ v =>
      ⟨fun _ h => splitting_left (fun w => value_of_left h ((p w.1).2, (q w.2).2)) v,
        fun _ h => splitting_right (fun w => value_of_right h ((p w.1).2, (q w.2).2)) v⟩,
    fun _ _ _ v => ⟨fun _ h => splitting_left (fun w => value_of_left h (p w.1, q w.2)) v,
        fun _ h => splitting_right (fun w => value_of_right (ι := Bool × Bool) (κ := Bool × Bool) h (p w.1, q w.2)) v⟩,
    fun _ _ _ v => ⟨fun _ h => splitting_left (fun w => value_of_left h (p w.1, q w.2)) v,
        fun _ h => splitting_right (fun w => value_of_right (ι := Bool × Bool) (κ := Bool × Bool) h (p w.1, q w.2)) v⟩⟩

/-- The line at a pair of points. -/
abbrev pairLine (r : Bool × Bool) : Sector pairs pairs := pairSector fun _ : Unit => r

/-- A family of one point multiplies by a number. -/
theorem multiply_unit (χ : M.Elements →⋆ₐ[ℂ] ℂ) (x : M.Elements) :
    multiply (fun _ : Unit => χ) x = χ x • 1 :=
  ContinuousLinearMap.ext fun v => lp.ext (funext fun w => multiply_apply _ x v w)

/-- Numbers act on a tensor product through either factor as numbers. -/
theorem amp_smul_one {X Y : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] (c : ℂ) (w : HilbertTensor X Y) :
    leftAmp (c • 1) w = c • w ∧ rightAmp (c • 1) w = c • w :=
  ⟨DFunLike.congr_fun (HilbertTensor.ext (f := leftAmp (c • 1))
      (g := c • ContinuousLinearMap.id ℂ (HilbertTensor X Y)) fun ξ η =>
        (leftAmp_tensorVector _ ξ η).trans (smul_tensorVector c ξ η)) w,
    DFunLike.congr_fun (HilbertTensor.ext (f := rightAmp (c • 1))
      (g := c • ContinuousLinearMap.id ℂ (HilbertTensor X Y)) fun ξ η =>
        (rightAmp_tensorVector _ ξ η).trans (tensorVector_smul c ξ η)) w⟩

/-- The values of functions tell two points apart. -/
theorem eq_of_values {a b : Bool}
    (h : ∀ x : (SubsetNet.alg Bool).Elements, SubsetNet.value a x = SubsetNet.value b x) :
    a = b := by
  obtain ⟨x, hx⟩ := isCoordinates_value.exists_eq (fun c : Bool => if c = a then (1 : ℂ) else 0) 1
    (fun c => by split <;> simp)
  by_contra hab
  have := h x
  rw [hx, hx, if_pos rfl, if_neg (Ne.symm hab)] at this
  exact one_ne_zero this

variable {r s r' s' : Bool × Bool} {L : Sector quadruples quadruples}
  {U : L.space ≃ₗᵢ[ℂ] HilbertTensor (pairLine r).space (pairLine s).space}
  {U' : L.space ≃ₗᵢ[ℂ] HilbertTensor (pairLine r').space (pairLine s').space}

/-- Two numbers that act alike on the space of such a product are equal. -/
theorem eq_of_smul {c c' : ℂ}
    (U : L.space ≃ₗᵢ[ℂ] HilbertTensor (pairLine r).space (pairLine s).space)
    (h : ∀ v : L.space, c • v = c' • v) : c = c' := by
  have hδ : ‖tensorVector (delta () : GroupL2 Unit) (delta () : GroupL2 Unit)‖ = 1 := by
    rw [norm_tensorVector, norm_delta, mul_one]
  have hv : U.symm (tensorVector (delta () : GroupL2 Unit) (delta () : GroupL2 Unit)) ≠ 0 :=
    fun h0 => one_ne_zero (hδ.symm.trans ((congrArg norm
      ((map_eq_zero_iff U.symm U.symm.injective).1 h0)).trans norm_zero))
  exact smul_left_injective ℂ hv (h _)

/-- A white interval acts on the product of two lines through the values at the first points. -/
theorem white_smul (h : Sector.IsTensor twoPairs twoPairs (pairLine r) (pairLine s) L U)
    (J : Interval) (hJ : J.IsWhite) (z : ((constantNet (Bool × Bool)).alg J).Elements)
    (v : L.space) :
    (∀ x, twoPoints.iso J z = leftFactor _ x → L.white J hJ z v = SubsetNet.value r.1 x • v) ∧
      ∀ y, twoPoints.iso J z = rightFactor _ y → L.white J hJ z v = SubsetNet.value s.1 y • v :=
  ⟨fun x hz => U.injective (((h.1 J hJ z v).1 x hz).trans ((congrArg (leftAmp · (U v))
      (multiply_unit (SubsetNet.value r.1) x)).trans ((amp_smul_one _ _).1.trans
        (map_smul U _ v).symm))),
    fun y hz => U.injective (((h.1 J hJ z v).2 y hz).trans ((congrArg (rightAmp · (U v))
      (multiply_unit (SubsetNet.value s.1) y)).trans ((amp_smul_one _ _).2.trans
        (map_smul U _ v).symm)))⟩

/-- A black interval acts on the product of two lines through the values at the second points. -/
theorem black_smul (h : Sector.IsTensor twoPairs twoPairs (pairLine r) (pairLine s) L U)
    (J : Interval) (hJ : J.IsBlack) (z : ((constantNet (Bool × Bool)).alg J).Elements)
    (v : L.space) :
    (∀ x, twoPoints.iso J z = leftFactor _ x → L.black J hJ z v = SubsetNet.value r.2 x • v) ∧
      ∀ y, twoPoints.iso J z = rightFactor _ y → L.black J hJ z v = SubsetNet.value s.2 y • v :=
  ⟨fun x hz => U.injective (((h.2.1 J hJ z v).1 x hz).trans ((congrArg (leftAmp · (U v))
      (multiply_unit (SubsetNet.value r.2) x)).trans ((amp_smul_one _ _).1.trans
        (map_smul U _ v).symm))),
    fun y hz => U.injective (((h.2.1 J hJ z v).2 y hz).trans ((congrArg (rightAmp · (U v))
      (multiply_unit (SubsetNet.value s.2) y)).trans ((amp_smul_one _ _).2.trans
        (map_smul U _ v).symm)))⟩

/-- **White intervals tell the first points**: a sector is the product of the lines at two pairs
for at most one choice of their first points. -/
theorem fst_eq_of_white (h : Sector.IsTensor twoPairs twoPairs (pairLine r) (pairLine s) L U)
    (h' : Sector.IsTensor twoPairs twoPairs (pairLine r') (pairLine s') L U') :
    r.1 = r'.1 ∧ s.1 = s'.1 := by
  let J : Interval := ⟨-1, -1 / 2, by norm_num⟩
  have hJ : J.IsWhite := ⟨by norm_num [J], by norm_num [J]⟩
  refine ⟨eq_of_values fun x => eq_of_smul U fun v => ?_,
    eq_of_values fun y => eq_of_smul U fun v => ?_⟩
  · obtain ⟨z, hz⟩ := (twoPoints.bijective J).2 (leftFactor _ x)
    exact ((white_smul h J hJ z v).1 x hz).symm.trans ((white_smul h' J hJ z v).1 x hz)
  · obtain ⟨z, hz⟩ := (twoPoints.bijective J).2 (rightFactor _ y)
    exact ((white_smul h J hJ z v).2 y hz).symm.trans ((white_smul h' J hJ z v).2 y hz)

/-- **Black intervals tell the second points.** -/
theorem snd_eq_of_black (h : Sector.IsTensor twoPairs twoPairs (pairLine r) (pairLine s) L U)
    (h' : Sector.IsTensor twoPairs twoPairs (pairLine r') (pairLine s') L U') :
    r.2 = r'.2 ∧ s.2 = s'.2 := by
  let J : Interval := ⟨1 / 2, 1, by norm_num⟩
  have hJ : J.IsBlack := ⟨by norm_num [J], by norm_num [J]⟩
  refine ⟨eq_of_values fun x => eq_of_smul U fun v => ?_,
    eq_of_values fun y => eq_of_smul U fun v => ?_⟩
  · obtain ⟨z, hz⟩ := (twoPoints.bijective J).2 (leftFactor _ x)
    exact ((black_smul h J hJ z v).1 x hz).symm.trans ((black_smul h' J hJ z v).1 x hz)
  · obtain ⟨z, hz⟩ := (twoPoints.bijective J).2 (rightFactor _ y)
    exact ((black_smul h J hJ z v).2 y hz).symm.trans ((black_smul h' J hJ z v).2 y hz)

end Functions

section Hom

variable {A A' B B' P Q : Net} {D E : BicolouredNet A B} {D' E' : BicolouredNet A' B'}
  {F G : BicolouredNet P Q} {H H' H'' : Sector D E} {K K' K'' : Sector D' E'}
  {L L' L'' : Sector F G} {U : L.space ≃ₗᵢ[ℂ] HilbertTensor H.space K.space}
  {U' : L'.space ≃ₗᵢ[ℂ] HilbertTensor H'.space K'.space}
  {U'' : L''.space ≃ₗᵢ[ℂ] HilbertTensor H''.space K''.space}

/-- At most one intertwiner is a tensor product. -/
theorem isTensorHom_unique {a : Sector.Hom H H'} {b : Sector.Hom K K'} {c c' : Sector.Hom L L'}
    (h : Sector.IsTensorHom U U' a b c) (h' : Sector.IsTensorHom U U' a b c') :
    c.toCLM = c'.toCLM := by
  have he : U'.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (c.toCLM.comp U.symm.toContinuousLinearEquiv.toContinuousLinearMap) =
      U'.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (c'.toCLM.comp U.symm.toContinuousLinearEquiv.toContinuousLinearMap) :=
    HilbertTensor.ext fun ξ η => (h ξ η).trans (h' ξ η).symm
  refine ContinuousLinearMap.ext fun v => U'.injective ?_
  obtain ⟨w, rfl⟩ := U.symm.surjective v
  exact DFunLike.congr_fun he w

/-- Any two intertwiners have a tensor product. -/
theorem exists_tensorHom {τ : Net.TensorProduct A A' P} {σ : Net.TensorProduct B B' Q}
    {φ : BicolouredNet.TensorProduct τ σ D D' F} {ψ : BicolouredNet.TensorProduct τ σ E E' G}
    (h : Sector.IsTensor φ ψ H K L U) (h' : Sector.IsTensor φ ψ H' K' L' U')
    (a : Sector.Hom H H') (b : Sector.Hom K K') :
    ∃ c : Sector.Hom L L', Sector.IsTensorHom U U' a b c :=
  FieldTheoryResults.ConformalNets.exists_isTensorHom h h' a b

/-- The identity intertwiner of a sector. -/
def idHom (H : Sector D E) : Sector.Hom H H where
  toCLM := ContinuousLinearMap.id ℂ H.space
  comm_white _ _ _ := rfl
  comm_black _ _ _ := rfl
  comm_upper _ _ _ := rfl
  comm_lower _ _ _ := rfl

/-- The tensor product of identities is the identity. -/
theorem isTensorHom_id : Sector.IsTensorHom U U (idHom H) (idHom K) (idHom L) :=
  fun ξ η => U.apply_symm_apply (tensorVector ξ η)

/-- Tensor products of intertwiners compose. -/
theorem isTensorHom_comp {a : Sector.Hom H H'} {a' : Sector.Hom H' H''} {a'' : Sector.Hom H H''}
    {b : Sector.Hom K K'} {b' : Sector.Hom K' K''} {b'' : Sector.Hom K K''}
    {c : Sector.Hom L L'} {c' : Sector.Hom L' L''} {c'' : Sector.Hom L L''}
    (ha : a''.toCLM = a'.toCLM ∘L a.toCLM) (hb : b''.toCLM = b'.toCLM ∘L b.toCLM)
    (hc : c''.toCLM = c'.toCLM ∘L c.toCLM) (h : Sector.IsTensorHom U U' a b c)
    (h' : Sector.IsTensorHom U' U'' a' b' c') : Sector.IsTensorHom U U'' a'' b'' c'' :=
  fun ξ η => by
    rw [ha, hb, hc]
    show U'' (c'.toCLM (c.toCLM (U.symm (tensorVector ξ η)))) = _
    rw [show c.toCLM (U.symm (tensorVector ξ η)) =
      U'.symm (tensorVector (a.toCLM ξ) (b.toCLM η)) from
      U'.injective ((h ξ η).trans (U'.apply_symm_apply _).symm)]
    exact h' _ _

end Hom

/-- A scalar multiple of the identity of a line sector. -/
def scalarHom (c : ℂ) : Sector.Hom lineSector₀ lineSector₀ where
  toCLM := c • ContinuousLinearMap.id ℂ ℂ
  comm_white _ _ x := (act_comm_all x _).symm
  comm_black _ _ x := (act_comm_all x _).symm
  comm_upper _ _ x := (act_comm_all x _).symm
  comm_lower _ _ x := (act_comm_all x _).symm

/-- The tensor product of two scalars is their product. -/
theorem isTensorHom_scalarHom (a b : ℂ) :
    Sector.IsTensorHom (lineIso ℂ) (lineIso ℂ) (scalarHom a) (scalarHom b)
      (scalarHom (a * b)) := fun ξ η => by
  change lineIso ℂ ((a * b) • (lineIso ℂ).symm (tensorVector ξ η)) =
    tensorVector (a • ξ) (b • η)
  rw [map_smul, LinearIsometryEquiv.apply_symm_apply, smul_tensorVector, tensorVector_smul,
    smul_smul]
  rfl

/-- The identity is not the tensor product of the identity with twice the identity. -/
theorem not_isTensorHom_double :
    ¬ Sector.IsTensorHom (lineIso ℂ) (lineIso ℂ) (idHom lineSector₀) (scalarHom 2)
      (idHom lineSector₀) := fun h => by
  have h1 : tensorVector (1 : ℂ) (1 : ℂ) = tensorVector (1 : ℂ) ((2 : ℂ) • (1 : ℂ)) :=
    ((lineIso ℂ).apply_symm_apply _).symm.trans (h (1 : ℂ) (1 : ℂ))
  have h2 := congrArg norm h1
  simp at h2

end ConformalNet.SectorTensorTests

end
