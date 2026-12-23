import Canon.AlgebraicGeometry.Group.Action.Interpolation
import Canon.AlgebraicGeometry.AffineGrassmannian.LoopRotation
import Canon.Lemmas.ComplementaryLemmas.FourFunctors.Vanishing

universe u v₁ v₂ u₁ u₂

open CategoryTheory Limits

noncomputable section

namespace AlgebraicGeometry.Interpolation.Sanity

variable {k : Type u} [CommRing k]

/-- The `ℚ`-algebra `ℚ`. -/
abbrev Q : CommAlgCat.{0} ℚ := .of ℚ ℚ

/-- A `ℚ`-point of `X = 𝔸²`. -/
abbrev pt (a b : ℚ) : (hyperbolaFamily (k := ℚ)).obj Q := ((a, b) : ℚ × ℚ)

/-- The `ℚ`-point `(2, 3)` lies on the hyperbola `X₆` and not on `X₅`; fails if `X → 𝔸¹` is not
`(τ₁, τ₂) ↦ τ₁τ₂` (e.g. `τ₁ + τ₂`) or `X_t` is the fibre of another map (e.g. of `τ₁`).
Catalogue: rt-con-family-hyperbolas-x-1. -/
theorem pt_two_three_mem_hyperbolaFiber :
    pt 2 3 ∈ (hyperbolaFiber (6 : ℚ)).obj Q ∧ pt 2 3 ∉ (hyperbolaFiber (5 : ℚ)).obj Q := by
  refine ⟨?_, ?_⟩
  · change (2 : ℚ) * 3 = algebraMap ℚ ℚ 6
    norm_num
  · change ¬ ((2 : ℚ) * 3 = algebraMap ℚ ℚ 5)
    norm_num

/-- `X₀⁺ = {τ₂ = 0}` contains `(1, 0)` and not `(0, 1)`; fails if the branches are swapped.
Catalogue: rt-con-family-hyperbolas-x-1. -/
theorem hyperbolaFiberPos_test :
    pt 1 0 ∈ (hyperbolaFiberPos (k := ℚ)).obj Q ∧ pt 0 1 ∉ (hyperbolaFiberPos (k := ℚ)).obj Q :=
  ⟨rfl, one_ne_zero⟩

/-- `X₀⁻ = {τ₁ = 0}` contains `(0, 1)` and not `(1, 0)`; fails if the branches are swapped.
Catalogue: rt-con-family-hyperbolas-x-1. -/
theorem hyperbolaFiberNeg_test :
    pt 0 1 ∈ (hyperbolaFiberNeg (k := ℚ)).obj Q ∧ pt 1 0 ∉ (hyperbolaFiberNeg (k := ℚ)).obj Q :=
  ⟨rfl, one_ne_zero⟩

/-- On points with values in a domain, `X₀ = X₀⁺ ∪ X₀⁻` (characterisation); fails if a branch
is cut out by the wrong coordinate or `X₀` is not the fibre of `τ₁τ₂` over `0`.
Catalogue: rt-con-family-hyperbolas-x-1. -/
theorem mem_hyperbolaFiber_zero_iff (τ : (hyperbolaFamily (k := ℚ)).obj Q) :
    τ ∈ (hyperbolaFiber (0 : ℚ)).obj Q ↔
      τ ∈ (hyperbolaFiberPos (k := ℚ)).obj Q ∨ τ ∈ (hyperbolaFiberNeg (k := ℚ)).obj Q := by
  change (τ.1 : ℚ) * τ.2 = algebraMap ℚ ℚ 0 ↔ (τ.2 : ℚ) = 0 ∨ (τ.1 : ℚ) = 0
  rw [map_zero, mul_eq_zero, or_comm]

/-- `(2, 3) · (1, 1) = (2, 3)`: `λᵢ` scales `τᵢ`; fails if the factors are swapped.
Catalogue: rt-con-tautological-1-1-action-hyperbola-family-x. -/
theorem hyperbolaSmul_test :
    hyperbolaSmul (R := Q) ((2, 3) : ℚ × ℚ) (pt 1 1) = pt 2 3 := by
  change (((2 : ℚ) * 1, (3 : ℚ) * 1) : ℚ × ℚ) = (2, 3)
  norm_num

/-- The action covers `λ₁λ₂ ·` on `𝔸¹` (characterisation); fails if one factor acts on both
coordinates.
Catalogue: rt-con-tautological-1-1-action-hyperbola-family-x. -/
theorem hyperbolaFamilyProj_hyperbolaSmul {R : CommAlgCat.{u} k} (l : R × R)
    (τ : (hyperbolaFamily (k := k)).obj R) :
    hyperbolaFamilyProj.app R (hyperbolaSmul l τ) = l.1 * l.2 * hyperbolaFamilyProj.app R τ := by
  change l.1 * τ.1 * (l.2 * τ.2) = l.1 * l.2 * (τ.1 * τ.2)
  ring

/-- `2 · (1, 1) = (2, 1/2)` for the anti-diagonal action; fails for the diagonal action or the
inverse one.
Catalogue: rt-con-tautological-1-1-action-hyperbola-family-x. -/
theorem hyperbolaAntidiagonalAction_test :
    (hyperbolaAntidiagonalAction (k := ℚ)).smul (R := Q) (Units.mk0 2 two_ne_zero) (pt 1 1) =
      pt 2 2⁻¹ := by
  change (((2 : ℚ) * 1, (2 : ℚ)⁻¹ * 1) : ℚ × ℚ) = (2, 2⁻¹)
  norm_num

/-- The anti-diagonal action preserves every fibre `X_t` (characterisation); fails for the
diagonal action, which moves `X_t` to `X_{s²t}`.
Catalogue: rt-con-tautological-1-1-action-hyperbola-family-x. -/
theorem hyperbolaAntidiagonalAction_mem_hyperbolaFiber (t : k) {R : CommAlgCat.{u} k} (s : Rˣ)
    (τ : (hyperbolaFamily (k := k)).obj R) (h : τ ∈ (hyperbolaFiber t).obj R) :
    hyperbolaAntidiagonalAction.smul s τ ∈ (hyperbolaFiber t).obj R := by
  change (s : R) * τ.1 * (((s⁻¹ : Rˣ) : R) * τ.2) = algebraMap k R t
  rw [← h]
  change (s : R) * τ.1 * (((s⁻¹ : Rˣ) : R) * τ.2) = τ.1 * τ.2
  rw [mul_mul_mul_comm, Units.mul_inv, one_mul]

/-- On the `ℚ`-point `(1, 2)` of `X₂`, `2 · (1, 2) = (2, 1)` for the action on the fibre; fails for
the inverse action `(s⁻¹τ₁, sτ₂)`, which gives `(1/2, 4)`.
Catalogue: rt-con-tautological-1-1-action-hyperbola-family-x. -/
theorem hyperbolaFiberAction_test :
    ((hyperbolaFiberAction (2 : ℚ)).smul (R := Q) (Units.mk0 2 two_ne_zero)
      ⟨pt 1 2, by change (1 : ℚ) * 2 = algebraMap ℚ ℚ 2; norm_num⟩).1 = pt 2 1 := by
  change (((2 : ℚ) * 1, (2 : ℚ)⁻¹ * 2) : ℚ × ℚ) = (2, 1)
  norm_num

/-- The inclusion `X_t → X` intertwines the action on `X_t` with the anti-diagonal action on `X`
(characterisation: the action on `X_t` is the restriction); fails for any other action on `X_t`.
Catalogue: rt-con-tautological-1-1-action-hyperbola-family-x. -/
theorem hyperbolaFiber_ι_hyperbolaFiberAction (t : k) {R : CommAlgCat.{u} k} (s : Rˣ)
    (τ : (hyperbolaFiber t).toFunctor.obj R) :
    (hyperbolaFiber t).ι.app R ((hyperbolaFiberAction t).smul s τ) =
      hyperbolaAntidiagonalAction.smul s ((hyperbolaFiber t).ι.app R τ) :=
  rfl

/-- `X_t(R) ≃ X_S(R)` for `S = pt` over `t`, the carrier `HyperbolaFamily` of
`LoopRotation`'s pointwise realisation of (2.4): `(τ₁, τ₂) ↦ (τ₁, τ₂, pt)`. -/
def hyperbolaFiberEquiv (t : k) (R : CommAlgCat.{u} k) :
    (hyperbolaFiber t).toFunctor.obj R ≃
      HyperbolaFamily R (fun _ : PUnit.{1} => algebraMap k R t) where
  toFun x := ⟨x.1.1, x.1.2, PUnit.unit, x.2⟩
  invFun y := ⟨(y.τ₁, y.τ₂), y.eq⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Agreement with `LoopRotation` (characterisation): `X_t(R) ≃ X_S(R)` for `S = pt` over `t`
intertwines `hyperbolaFiberAction t` with the `MulAction Rˣ` on `HyperbolaFamily`, both
`s · (τ₁, τ₂) = (sτ₁, s⁻¹τ₂)`; fails for any other action on `X_t` (e.g. the inverse one).
Catalogue: rt-con-anti-diagonal-gm-action-x-s, rt-con-tautological-1-1-action-hyperbola-family-x. -/
theorem hyperbolaFiberEquiv_smul (t : k) (R : CommAlgCat.{u} k) (s : Rˣ)
    (x : (hyperbolaFiber t).toFunctor.obj R) :
    hyperbolaFiberEquiv t R ((hyperbolaFiberAction t).smul s x) = s • hyperbolaFiberEquiv t R x :=
  rfl

namespace HypRing

variable {R S : CommAlgCat.{u} k}

/-- A map out of `R[τ₁, τ₂]/(τ₁τ₂ − t)` is determined by `R`, `τ₁`, `τ₂`. -/
theorem hom_ext {t : R} {f g : hyperbolaRing R t ⟶ S}
    (h : ∀ r : R, f.hom ((hyperbolaRing.ι R t).hom r) = g.hom ((hyperbolaRing.ι R t).hom r))
    (h₀ : f.hom (hyperbolaRing.τ R t 0) = g.hom (hyperbolaRing.τ R t 0))
    (h₁ : f.hom (hyperbolaRing.τ R t 1) = g.hom (hyperbolaRing.τ R t 1)) : f = g := by
  refine CommAlgCat.hom_ext (Ideal.Quotient.algHom_ext _
    (MvPolynomial.algHom_ext' (AlgHom.ext fun r => h r) fun i => ?_))
  fin_cases i
  · exact h₀
  · exact h₁

/-- `lift f x y` sends `r ∈ R` to `f r`. -/
theorem lift_ι {t : R} (f : R ⟶ S) (x y : S) (h : x * y = f.hom t) (r : R) :
    (hyperbolaRing.lift f x y h).hom ((hyperbolaRing.ι R t).hom r) = f.hom r := by
  change (hyperbolaRing.lift f x y h).hom (Ideal.Quotient.mk _ (MvPolynomial.C r)) = _
  rw [hyperbolaRing.lift_mk, MvPolynomial.map_C, MvPolynomial.aeval_C]
  rfl

/-- `lift f x y` sends `τ₁` to `x`. -/
theorem lift_τ₀ {t : R} (f : R ⟶ S) (x y : S) (h : x * y = f.hom t) :
    (hyperbolaRing.lift f x y h).hom (hyperbolaRing.τ R t 0) = x := by
  change (hyperbolaRing.lift f x y h).hom (Ideal.Quotient.mk _ (MvPolynomial.X 0)) = _
  rw [hyperbolaRing.lift_mk, MvPolynomial.map_X, MvPolynomial.aeval_X]
  rfl

/-- `lift f x y` sends `τ₂` to `y`. -/
theorem lift_τ₁ {t : R} (f : R ⟶ S) (x y : S) (h : x * y = f.hom t) :
    (hyperbolaRing.lift f x y h).hom (hyperbolaRing.τ R t 1) = y := by
  change (hyperbolaRing.lift f x y h).hom (Ideal.Quotient.mk _ (MvPolynomial.X 1)) = _
  rw [hyperbolaRing.lift_mk, MvPolynomial.map_X, MvPolynomial.aeval_X]
  rfl

end HypRing

open HypRing

/-- The affine line `R ↦ R`. -/
abbrev line : CommAlgCat.{u} k ⥤ Type u where
  obj R := R
  map f := ↾fun x => f x
  map_id _ := rfl
  map_comp _ _ := rfl

/-- `𝔾ₘ` acting on `𝔸¹` with weight `1`, `t · z = t z`. -/
def linePos : GmAction (line (k := k)) where
  smul t z := (t : _) * z
  one_smul z := by simp
  mul_smul s t z := by simp [mul_assoc]
  map_smul f t z := by simp

/-- The trivial `𝔾ₘ`-action. -/
def trivialAction (Z : CommAlgCat.{u} k ⥤ Type u) : GmAction Z where
  smul _ z := z
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  map_smul _ _ _ := rfl

/-- Base change of `X_t` sends `τ₁` to `τ₁`. -/
theorem map'_τ₀ {R R' : CommAlgCat.{u} k} (φ : R ⟶ R') (t : R) (t' : R') (h : φ.hom t = t') :
    (hyperbolaRing.map' φ t t' h).hom (hyperbolaRing.τ R t 0) = hyperbolaRing.τ R' t' 0 :=
  lift_τ₀ _ _ _ _

/-- Base change of `X_t` sends `τ₂` to `τ₂`. -/
theorem map'_τ₁ {R R' : CommAlgCat.{u} k} (φ : R ⟶ R') (t : R) (t' : R') (h : φ.hom t = t') :
    (hyperbolaRing.map' φ t t' h).hom (hyperbolaRing.τ R t 1) = hyperbolaRing.τ R' t' 1 :=
  lift_τ₁ _ _ _ _

/-- `τ₁ : X_t → 𝔸¹` is a point of `Z̃` over `t` for `𝔸¹` with weight `1` (the coordinate of
weight `1` of `X_t`); fails if `Z̃` uses the inverse action on `X_t` or the inverse action on `Z`.
Catalogue: rt-def-interpolation-space-z-attached-gm-space-z. -/
theorem exists_interpolationSpace_tau (R : CommAlgCat.{u} k) (t : R) :
    ∃ x : (linePos (k := k)).interpolationSpace.obj R, x.1 = ⟨t, hyperbolaRing.τ R t 0⟩ :=
  ⟨⟨⟨t, hyperbolaRing.τ R t 0⟩, fun R' φ t' h s => by
    change (hyperbolaRing.scale s t').hom ((hyperbolaRing.map' φ t t' h).hom
        (hyperbolaRing.τ R t 0)) = _ * (hyperbolaRing.map' φ t t' h).hom (hyperbolaRing.τ R t 0)
    rw [map'_τ₀, hyperbolaRing.scale, lift_τ₀]
    rfl⟩, rfl⟩

/-- The point `τ₁` of `Z̃` over `t` for `𝔸¹` with weight `1`. -/
def tauPoint (R : CommAlgCat.{u} k) (t : R) : (linePos (k := k)).interpolationSpace.obj R :=
  ⟨⟨t, hyperbolaRing.τ R t 0⟩, by
    obtain ⟨x, hx⟩ := exists_interpolationSpace_tau R t
    rw [← hx]
    exact x.2⟩

/-- `τ₂ : X_t → 𝔸¹` (weight `-1`) is not a point of `Z̃` for `𝔸¹` with weight `1` (non-instance);
fails if the equivariance condition is dropped or taken with the wrong sign.
Catalogue: rt-def-interpolation-space-z-attached-gm-space-z. -/
theorem interpolationSpace_ne_tau (x : (linePos (k := ℚ)).interpolationSpace.obj Q) :
    x.1.2 ≠ hyperbolaRing.τ Q x.1.1 1 := by
  obtain ⟨⟨t, z⟩, hz⟩ := x
  intro hx
  change z = hyperbolaRing.τ Q t 1 at hx
  subst hx
  have h0 : (𝟙 Q : Q ⟶ Q).hom t = t := rfl
  have h := hz Q (𝟙 Q) t h0 (Units.mk0 2 two_ne_zero)
  change (hyperbolaRing.scale _ t).hom ((hyperbolaRing.map' (𝟙 Q) t t h0).hom
      (hyperbolaRing.τ Q t 1)) = _ * (hyperbolaRing.map' (𝟙 Q) t t h0).hom
        (hyperbolaRing.τ Q t 1) at h
  rw [map'_τ₁, hyperbolaRing.scale, lift_τ₁] at h
  have h2 := congrArg (hyperbolaRing.evalSection₂ t).hom h
  rw [map_mul, map_mul, Units.coe_map, MonoidHom.coe_coe, hyperbolaRing.evalSection₂, lift_ι,
    lift_ι, lift_τ₁] at h2
  norm_num at h2

/-- `R → R[τ₁, τ₂]/(τ₁τ₂ − t)` commutes with the anti-diagonal action. -/
theorem ι_comp_scale {R : CommAlgCat.{u} k} (s : Rˣ) (t : R) :
    hyperbolaRing.ι R t ≫ hyperbolaRing.scale s t = hyperbolaRing.ι R t :=
  CommAlgCat.hom_ext (AlgHom.ext fun r => by
    rw [CommAlgCat.hom_comp, AlgHom.comp_apply, hyperbolaRing.scale, lift_ι])

/-- `R → R[τ₁, τ₂]/(τ₁τ₂ − t)` commutes with base change. -/
theorem ι_comp_map' {R R' : CommAlgCat.{u} k} (φ : R ⟶ R') (t : R) (t' : R') (h : φ.hom t = t') :
    hyperbolaRing.ι R t ≫ hyperbolaRing.map' φ t t' h = φ ≫ hyperbolaRing.ι R' t' :=
  CommAlgCat.hom_ext (AlgHom.ext fun r => by
    rw [CommAlgCat.hom_comp, AlgHom.comp_apply, hyperbolaRing.map', lift_ι])

/-- For the trivial action every `(t, z) ∈ 𝔸¹ × Z` gives a point of `Z̃` over `t` (the constant map
`X_t → Z` at `z`), with `π₁ = z` (here `Z̃ = 𝔸¹ × Z`); fails if `Z̃` records only `t` or imposes
more than equivariance.
Catalogue: rt-def-interpolation-space-z-attached-gm-space-z. -/
theorem exists_interpolationSpace_const {Z : CommAlgCat.{u} k ⥤ Type u} {R : CommAlgCat.{u} k}
    (t : R) (z : Z.obj R) : ∃ x : (trivialAction Z).interpolationSpace.obj R,
      x.1.1 = t ∧ (trivialAction Z).interpolationProj₁.app R x = z := by
  refine ⟨⟨⟨t, Z.map (hyperbolaRing.ι R t) z⟩, fun R' φ t' h s => ?_⟩, rfl, ?_⟩
  · dsimp only
    change Z.map _ (Z.map _ (Z.map _ z)) = Z.map _ (Z.map _ z)
    rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← Functor.map_comp_apply,
      ← Category.assoc, ι_comp_map', Category.assoc, ι_comp_scale]
  · change Z.map (hyperbolaRing.evalSection₁ t) (Z.map (hyperbolaRing.ι R t) z) = z
    rw [← Functor.map_comp_apply]
    exact (congrArg (fun f => Z.map f z) (CommAlgCat.hom_ext (AlgHom.ext fun r => by
      rw [CommAlgCat.hom_comp, AlgHom.comp_apply, hyperbolaRing.evalSection₁, lift_ι]))).trans
      (Z.map_id_apply _ z)

/-- For the trivial action on `𝔸¹`, `τ₁ : X_t → 𝔸¹` is not a point of `Z̃` (reverse
direction: a point of `Z̃ = 𝔸¹ × Z` is constant along `X_t`, and `τ₁` is not); fails if the
equivariance condition is dropped or does not act on `X_t`.
Catalogue: rt-def-interpolation-space-z-attached-gm-space-z. -/
theorem interpolationSpace_trivialAction_ne_tau
    (x : (trivialAction (forget (CommAlgCat.{0} ℚ))).interpolationSpace.obj Q) :
    x.1.2 ≠ hyperbolaRing.τ Q x.1.1 0 := by
  obtain ⟨⟨t, z⟩, hz⟩ := x
  intro hx
  change z = hyperbolaRing.τ Q t 0 at hx
  subst hx
  have h0 : (𝟙 Q : Q ⟶ Q).hom t = t := rfl
  have h := hz Q (𝟙 Q) t h0 (Units.mk0 2 two_ne_zero)
  change (hyperbolaRing.scale _ t).hom ((hyperbolaRing.map' (𝟙 Q) t t h0).hom
      (hyperbolaRing.τ Q t 0)) = (hyperbolaRing.map' (𝟙 Q) t t h0).hom (hyperbolaRing.τ Q t 0) at h
  rw [map'_τ₀, hyperbolaRing.scale, lift_τ₀] at h
  have h2 := congrArg (hyperbolaRing.evalSection₁ t).hom h
  rw [map_mul, hyperbolaRing.evalSection₁, lift_ι, lift_τ₀] at h2
  norm_num at h2

/-- The point `τ₁` over `2` lies in the fibre `Z̃₂` and not in `Z̃₃`; fails if the fibre over `t`
is cut out at another point of `𝔸¹` (e.g. `-t`).
Catalogue: rt-def-interpolation-space-z-attached-gm-space-z. -/
theorem tauPoint_mem_interpolationFiber :
    tauPoint Q 2 ∈ ((linePos (k := ℚ)).interpolationFiber 2).obj Q ∧
      tauPoint Q 2 ∉ ((linePos (k := ℚ)).interpolationFiber 3).obj Q := by
  refine ⟨?_, ?_⟩
  · change (2 : ℚ) = algebraMap ℚ ℚ 2
    simp
  · change ¬ ((2 : ℚ) = algebraMap ℚ ℚ 3)
    norm_num

/-- `p(τ₁) = t` for the point `τ₁` over `t = 2`; fails if `p` is not the tautological projection.
Catalogue: rt-con-structure-morphisms-1-2-p-interpolation-space. -/
theorem interpolationToLine_tauPoint :
    ((linePos (k := ℚ)).interpolationToLine.app Q (tauPoint Q 2)).down = (2 : ℚ) := rfl

/-- `π₁(τ₁) = 1`: `τ₁` evaluated at `σ₁(t) = (1, t)` (characterisation); fails if `π₁` restricts
along `σ₂`.
Catalogue: rt-con-structure-morphisms-1-2-p-interpolation-space. -/
theorem interpolationProj₁_tauPoint {R : CommAlgCat.{u} k} (t : R) :
    (linePos (k := k)).interpolationProj₁.app R (tauPoint R t) = (1 : R) := by
  change (hyperbolaRing.evalSection₁ t).hom (hyperbolaRing.τ R t 0) = 1
  rw [hyperbolaRing.evalSection₁, lift_τ₀]

/-- `π₂(τ₁) = t`: `τ₁` evaluated at `σ₂(t) = (t, 1)` (characterisation); fails if `π₂` restricts
along `σ₁`.
Catalogue: rt-con-structure-morphisms-1-2-p-interpolation-space. -/
theorem interpolationProj₂_tauPoint {R : CommAlgCat.{u} k} (t : R) :
    (linePos (k := k)).interpolationProj₂.app R (tauPoint R t) = t := by
  change (hyperbolaRing.evalSection₂ t).hom (hyperbolaRing.τ R t 0) = t
  rw [hyperbolaRing.evalSection₂, lift_τ₀]

/-- `p̃` composed with the product projections is `(p, π₁, π₂)` in this order (characterisation);
fails if `π₁` and `π₂` are exchanged in `p̃`.
Catalogue: rt-con-structure-morphisms-1-2-p-interpolation-space. -/
theorem interpolationStructureMap_comp {Z : CommAlgCat.{u} k ⥤ Type u} (a : GmAction Z) :
    a.interpolationStructureMap ≫ prod.fst = a.interpolationToLine ∧
      a.interpolationStructureMap ≫ prod.snd ≫ prod.fst = a.interpolationProj₁ ∧
        a.interpolationStructureMap ≫ prod.snd ≫ prod.snd = a.interpolationProj₂ := by
  refine ⟨prod.lift_fst _ _, ?_, ?_⟩
  · rw [GmAction.interpolationStructureMap, prod.lift_snd_assoc, prod.lift_fst]
  · rw [GmAction.interpolationStructureMap, prod.lift_snd_assoc, prod.lift_snd]

/-- `X₀⁻ ≅ 𝔸¹₋` followed by `1 ∈ 𝔸¹₋` is `σ₂(0) = (0, 1)`. -/
theorem restrictNeg_comp_polyEval_one {R : CommAlgCat.{u} k} {t : R} (h : t = 0) :
    hyperbolaRing.restrictNeg h ≫ GmAction.polyEval 1 = hyperbolaRing.evalSection₂ t := by
  refine hom_ext (fun r => ?_) ?_ ?_ <;>
    simp only [CommAlgCat.hom_comp, AlgHom.comp_apply, hyperbolaRing.restrictNeg,
      hyperbolaRing.evalSection₂]
  · erw [lift_ι, lift_ι]
    change Polynomial.aeval (1 : R) (Polynomial.C r) = r
    simp
  · erw [lift_τ₀, lift_τ₀]
    change Polynomial.aeval (1 : R) (0 : Polynomial R) = t
    simp [h]
  · erw [lift_τ₁, lift_τ₁]
    change Polynomial.aeval (1 : R) (Polynomial.X : Polynomial R) = 1
    simp

/-- Diagram (2.10), `Z⁺` side: the canonical map followed by `p⁺` is `π₁` on `Z̃₀`; fails if
`X₀⁺ ≅ 𝔸¹` is not `s ↦ (s, 0)` (e.g. `s ↦ (-s, 0)`).
Catalogue: rt-con-canonical-morphism-degenerate-fiber-attractor-repeller-fiber. -/
theorem interpolationZeroToAttractorRepeller_fst {Z : CommAlgCat.{u} k ⥤ Type u}
    (a : GmAction Z) : a.interpolationZeroToAttractorRepeller ≫ pullback.fst _ _ ≫
      a.attractorToSpace 1 = (a.interpolationFiber 0).ι ≫ a.interpolationProj₁ := by
  have e {R : CommAlgCat.{u} k} {t : R} (h : t = 0) :
      hyperbolaRing.restrictPos h ≫ GmAction.polyEval 1 = hyperbolaRing.evalSection₁ t := by
    refine hom_ext (fun r => ?_) ?_ ?_ <;>
      simp only [CommAlgCat.hom_comp, AlgHom.comp_apply, hyperbolaRing.restrictPos,
        hyperbolaRing.evalSection₁]
    · erw [lift_ι, lift_ι]
      change Polynomial.aeval (1 : R) (Polynomial.C r) = r
      simp
    · erw [lift_τ₀, lift_τ₀]
      change Polynomial.aeval (1 : R) (Polynomial.X : Polynomial R) = 1
      simp
    · erw [lift_τ₁, lift_τ₁]
      change Polynomial.aeval (1 : R) (0 : Polynomial R) = t
      simp [h]
  rw [GmAction.interpolationZeroToAttractorRepeller, ← Category.assoc, pullback.lift_fst]
  ext R x
  change Z.map _ (Z.map _ x.1.1.2) = Z.map _ x.1.1.2
  rw [← Functor.map_comp_apply, e]
  rfl

/-- Diagram (2.10), `Z⁻` side: the canonical map followed by `p⁻` is `π₂` on `Z̃₀`; fails if
`X₀⁻ ≅ 𝔸¹₋` is not `s ↦ (0, s)`.
Catalogue: rt-con-canonical-morphism-degenerate-fiber-attractor-repeller-fiber. -/
theorem interpolationZeroToAttractorRepeller_snd {Z : CommAlgCat.{u} k ⥤ Type u}
    (a : GmAction Z) : a.interpolationZeroToAttractorRepeller ≫ pullback.snd _ _ ≫
      a.attractorToSpace (-1) = (a.interpolationFiber 0).ι ≫ a.interpolationProj₂ := by
  rw [GmAction.interpolationZeroToAttractorRepeller, ← Category.assoc, pullback.lift_snd]
  ext R x
  change Z.map _ (Z.map _ x.1.1.2) = Z.map _ x.1.1.2
  rw [← Functor.map_comp_apply, restrictNeg_comp_polyEval_one]
  rfl

end AlgebraicGeometry.Interpolation.Sanity

namespace CategoryTheory.Triangulated.FourFunctorFormalism.BradenSanity

variable {C : Type u₁} [Category.{v₁} C] {D : C → Type u₂} [∀ X, Category.{v₂} (D X)]
  [∀ X, Preadditive (D X)] [∀ X, HasZeroObject (D X)] [∀ X, HasShift (D X) ℤ]
  [∀ X (n : ℤ), (shiftFunctor (D X) n).Additive] [∀ X, Pretriangulated (D X)]
  (F : FourFunctorFormalism C D) [HasTerminal C]

/-- `ω_Y ≅ f^! ω_{Y'}` for every `f : Y → Y'` (characterisation: `ω` is a `!`-pullback of the
point); fails if `ω_Y` is the `*`-pullback `π_Y^* e` (the constant sheaf).
Catalogue: rt-con-target-functor-kernels-q0-q1-unit-braden-adjunction. -/
theorem nonempty_dualizingObject_iso (e : D (⊤_ C)) {Y Y' : C} (f : Y ⟶ Y') :
    Nonempty (F.dualizingObject e Y ≅ (F.pullbackShriek f).obj (F.dualizingObject e Y')) := by
  have h : terminal.from Y = f ≫ terminal.from Y' := terminal.hom_ext _ _
  exact ⟨eqToIso (by rw [dualizingObject, h]) ≪≫
    (F.pullbackShriekComp f (terminal.from Y')).app e⟩

/-- `ω_pt ≅ e` (degenerate case: the point).
Catalogue: rt-con-target-functor-kernels-q0-q1-unit-braden-adjunction. -/
theorem nonempty_dualizingObject_terminal (e : D (⊤_ C)) :
    Nonempty (F.dualizingObject e (⊤_ C) ≅ e) := by
  have h : terminal.from (⊤_ C) = 𝟙 _ := terminal.hom_ext _ _
  exact ⟨eqToIso (by rw [dualizingObject, h]) ≪≫ (F.pullbackShriekId _).app e⟩

omit [HasTerminal C] in
/-- With `Z⁻ = Z⁰ = Z` and `p⁻ = q⁻ = 𝟙`, the target functor is `(q⁺)_• (p⁺)^!`; fails if the
correspondences are traversed in the opposite order (`(p⁺)_• (q⁺)^! (q⁻)_• (p⁻)^!`, the counit's
source) or `!` and `•` are exchanged.
Catalogue: rt-con-target-functor-kernels-q0-q1-unit-braden-adjunction. -/
theorem nonempty_bradenUnitTarget_id {Z Zp : C} (pPlus : Zp ⟶ Z) (qPlus : Zp ⟶ Z) (M : D Z) :
    Nonempty ((F.bradenUnitTarget pPlus qPlus (𝟙 Z) (𝟙 Z)).obj M ≅
      (F.pushforward qPlus).obj ((F.pullbackShriek pPlus).obj M)) :=
  ⟨(F.pushforwardId Z).app _ ≪≫ (F.pullbackShriekId Z).app _⟩

variable [HasBinaryProducts C] [HasPullbacks C]
variable {Z Z₀ Zp Zm : C} (pPlus : Zp ⟶ Z) (qPlus : Zp ⟶ Z₀) (pMinus : Zm ⟶ Z) (qMinus : Zm ⟶ Z₀)

/-- `(pr₂)_• Q₀ ≅ (p⁻ ∘ 'q⁺)_• ω` (characterisation); fails if the two factors of `p⁺ × p⁻` are
exchanged (the kernel of the transposed correspondence).
Catalogue: rt-con-target-functor-kernels-q0-q1-unit-braden-adjunction. -/
theorem nonempty_pushforward_snd_bradenKernel (e : D (⊤_ C)) :
    Nonempty ((F.pushforward prod.snd).obj (F.bradenKernel pPlus qPlus pMinus qMinus e) ≅
      (F.pushforward (pullback.snd qPlus qMinus ≫ pMinus)).obj (F.dualizingObject e _)) :=
  ⟨((F.pushforwardComp _ prod.snd).app _).symm ≪≫ eqToIso (by rw [prod.lift_snd])⟩

/-- `(pr₁)_• Q₀ ≅ (p⁺ ∘ 'q⁻)_• ω` (characterisation); fails if the two factors are exchanged.
Catalogue: rt-con-target-functor-kernels-q0-q1-unit-braden-adjunction. -/
theorem nonempty_pushforward_fst_bradenKernel (e : D (⊤_ C)) :
    Nonempty ((F.pushforward prod.fst).obj (F.bradenKernel pPlus qPlus pMinus qMinus e) ≅
      (F.pushforward (pullback.fst qPlus qMinus ≫ pPlus)).obj (F.dualizingObject e _)) :=
  ⟨((F.pushforwardComp _ prod.fst).app _).symm ≪≫ eqToIso (by rw [prod.lift_fst])⟩

omit [HasPullbacks C] in
/-- `(pr₁)_• Q₁ ≅ ω_Z` (characterisation: `Q₁` is supported on the diagonal with `ω_Z`); fails if
`Q₁` pushes forward the constant sheaf `π_Z^* e` instead of `ω_Z`.
Catalogue: rt-con-target-functor-kernels-q0-q1-unit-braden-adjunction. -/
theorem nonempty_pushforward_fst_diagonalKernel (e : D (⊤_ C)) (Z : C) :
    Nonempty ((F.pushforward prod.fst).obj (F.diagonalKernel e Z) ≅ F.dualizingObject e Z) :=
  ⟨((F.pushforwardComp (diag Z) prod.fst).app _).symm ≪≫
    eqToIso (by rw [diag, prod.lift_fst]; rfl) ≪≫ (F.pushforwardId Z).app _⟩

namespace Model

open ComplementaryLemmas ComplementaryLemmas.Vanishing MonoidalCategory

/-- `Q₁` on the point `Z = true` is not zero for `e = ℚ`; fails if `Q₁` is a zero object or pushes
forward anything but `ω_Z = e` along `Δ = 𝟙`.
Catalogue: rt-con-target-functor-kernels-q0-q1-unit-braden-adjunction. -/
theorem not_isZero_diagonalKernel_true : ¬ IsZero (model.diagonalKernel (𝟙_ Vec) true) :=
  fun h => not_isZero_unit (h.of_iso (eqToIso dualizingComplex_true.symm))

/-- `Q₁` on `Z = false` is `ω_false = f^! ℚ = 0` for the map `f` to the point, hence not `ℚ`; fails
if `ω_Z` is not the exceptional inverse image of `e` from the point.
Catalogue: rt-con-target-functor-kernels-q0-q1-unit-braden-adjunction. -/
theorem not_nonempty_diagonalKernel_false_iso :
    ¬ Nonempty (model.diagonalKernel (𝟙_ Vec) false ≅ 𝟙_ Vec) :=
  fun ⟨i⟩ => not_isZero_unit (isZero_dualizingComplex.of_iso i.symm)

/-- `Q₀` for `p^± = q^± = 𝟙 true` is not zero for `e = ℚ`; fails if `Q₀` is a zero object.
Catalogue: rt-con-target-functor-kernels-q0-q1-unit-braden-adjunction. -/
theorem not_isZero_bradenKernel_id :
    ¬ IsZero (model.bradenKernel (𝟙 true) (𝟙 true) (𝟙 true) (𝟙 true) (𝟙_ Vec)) := by
  have key (T : Bool) (h : T = true) : ¬ IsZero (model.dualizingObject (𝟙_ Vec) T) := by
    subst h
    exact not_isZero_diagonalKernel_true
  exact key _ (top_unique (leOfHom (pullback.lift (𝟙 true) (𝟙 true) rfl)))

/-- For `p⁺ = p⁻ = (false ⟶ true)`, `q⁺ = q⁻ = 𝟙 false`, the target functor
`(p⁻)_• (q⁻)^! (q⁺)_• (p⁺)^!` is not the identity, since `(p⁺)^!` is zero; fails if it does not pull
back along `p⁺`.
Catalogue: rt-con-target-functor-kernels-q0-q1-unit-braden-adjunction. -/
theorem not_nonempty_bradenUnitTarget_iso_id :
    ¬ Nonempty (model.bradenUnitTarget arrow (𝟙 false) arrow (𝟙 false) ≅ 𝟭 Vec) :=
  fun ⟨i⟩ => not_isZero_unit ((isZero_zeroFunctor (𝟙_ Vec)).of_iso (i.app (𝟙_ Vec)).symm)

end Model

end CategoryTheory.Triangulated.FourFunctorFormalism.BradenSanity
