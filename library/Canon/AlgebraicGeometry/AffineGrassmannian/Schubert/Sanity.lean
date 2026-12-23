import Canon.AlgebraicGeometry.AffineGrassmannian.Schubert
import Mathlib.Algebra.Polynomial.Degree.Units
import Mathlib.Data.ZMod.Defs
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.SplitIfs
import Mathlib.RingTheory.PowerSeries.Basic
import Canon.Models.GmArcPoint
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.RingTheory.HopfAlgebra.TensorProduct
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.LaurentSeries

noncomputable section

universe u

open WithConv HopfAlgebra AlgebraicGeometry AlgebraicGeometry.AffineGrassmannian

namespace AffineGrassmannianSchubertSanity

section Helpers

variable (k : Type u) [CommRing k] (H : Type u) [CommRing H] [HopfAlgebra k H]
  (R : Type u) [CommRing R] [Algebra k R]

/-- The trivial torsor `E⁰` on the disc: its trivialisations over `D` and `D*` are
`G(O)` and `G(F)`, with Mathlib's torsor structure of a group on itself. -/
abbrev trivialTorsor : DiscTorsor.{u} k H R where
  Triv := ArcGroup k H R
  GenTriv := LoopGroup k H R
  restrict := ArcGroup.toLoopGroup k H R
  restrict_smul g φ := map_mul _ g φ

/-- Right multiplication by `c ∈ G(F)`: the pullback `φ ↦ φ ∘ c` of generic trivialisations of
`E⁰` along the automorphism `c` of `E⁰|_{D*}`. -/
def rightMul (c : LoopGroup k H R) : LoopGroup k H R →[LoopGroup k H R] LoopGroup k H R where
  toFun x := x * c
  map_smul' g x := mul_assoc g x c

/-- The trivial cocharacter `𝔾_m → G`. -/
def trivialCocharacter : H →ₐc[k] LaurentPolynomial k :=
  (Bialgebra.unitBialgHom k _).comp (Bialgebra.counitBialgHom k H)

/-- `t^0 = 1` in the loop group. -/
theorem tPow_trivial : tPow k H (trivialCocharacter k H) = 1 :=
  Units.ext (WithConv.ofConv_injective (AlgHom.ext fun _ =>
    (LaurentPolynomial.toLaurentSeriesAlgHom k).commutes _))

/-- On `𝔾_m`, the convolution product evaluates at `T` as the product of values. -/
theorem gm_mul_apply {A : Type u} [CommRing A] [Algebra k A]
    (x y : Points k (LaurentPolynomial k) A) :
    ((x * y : Points k (LaurentPolynomial k) A) : WithConv (LaurentPolynomial k →ₐ[k] A))
        (LaurentPolynomial.T 1) =
      (x : WithConv (LaurentPolynomial k →ₐ[k] A)) (LaurentPolynomial.T 1) *
        (y : WithConv (LaurentPolynomial k →ₐ[k] A)) (LaurentPolynomial.T 1) := by
  rw [Units.val_mul]
  exact AddMonoidAlgebra.convMul_algHom_single_one _ _ _

/-- A point of `𝔾_m(A)` takes a unit value at `T`. -/
theorem gm_isUnit_apply {A : Type u} [CommRing A] [Algebra k A]
    (x : Points k (LaurentPolynomial k) A) :
    IsUnit ((x : WithConv (LaurentPolynomial k →ₐ[k] A)) (LaurentPolynomial.T 1)) :=
  IsUnit.of_mul_eq_one ((x : WithConv (LaurentPolynomial k →ₐ[k] A)) (LaurentPolynomial.T (-1)))
    (by rw [← map_mul, ← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero,
      map_one])

/-- On `𝔾_m` over a nontrivial `k`-algebra `A`, a loop with value `t` at `T` is not in `G(O)`. -/
theorem gm_not_mem_range (A : Type u) [CommRing A] [Algebra k A] [Nontrivial A]
    (x : LoopGroup k (LaurentPolynomial k) A)
    (hx : (x : WithConv (LaurentPolynomial k →ₐ[k] LaurentSeries A)).ofConv
      (LaurentPolynomial.T 1) = HahnSeries.single 1 1) :
    x ∉ (ArcGroup.toLoopGroup k (LaurentPolynomial k) A).range := by
  intro hmem
  obtain ⟨g, hg⟩ := MonoidHom.mem_range.1 hmem
  have hT := congrArg (fun u : LoopGroup k (LaurentPolynomial k) A =>
    (u : WithConv (LaurentPolynomial k →ₐ[k] LaurentSeries A)).ofConv (LaurentPolynomial.T 1)) hg
  let φ : LaurentPolynomial k →ₐ[k] PowerSeries A :=
    (g : WithConv (LaurentPolynomial k →ₐ[k] PowerSeries A)).ofConv
  change HahnSeries.ofPowerSeries ℤ A (φ (LaurentPolynomial.T 1)) = _ at hT
  rw [hx] at hT
  have hc : PowerSeries.constantCoeff (φ (LaurentPolynomial.T 1)) = 0 := by
    have h1 := HahnSeries.ofPowerSeries_apply_coeff (Γ := ℤ) (φ (LaurentPolynomial.T 1)) 0
    rw [Nat.cast_zero, hT, PowerSeries.coeff_zero_eq_constantCoeff_apply] at h1
    rw [← h1]
    exact HahnSeries.coeff_single_of_ne (by decide)
  have hu : φ (LaurentPolynomial.T 1) * φ (LaurentPolynomial.T (-1)) = 1 := by
    rw [← map_mul, ← LaurentPolynomial.T_add]; simp
  have := congrArg PowerSeries.constantCoeff hu
  simp [hc] at this

/-- On `𝔾_m`, `t^{id}` takes the value `t` at `T`. -/
theorem tPow_gm_apply :
    ((tPow k (LaurentPolynomial k) (BialgHom.id k _) : LoopGroup k (LaurentPolynomial k) k) :
      WithConv (LaurentPolynomial k →ₐ[k] LaurentSeries k)).ofConv (LaurentPolynomial.T 1) =
        HahnSeries.single 1 1 := by
  change LaurentPolynomial.toLaurentSeriesAlgHom k (LaurentPolynomial.T 1) = _
  rw [LaurentPolynomial.toLaurentSeriesAlgHom, LaurentPolynomial.T, AddMonoidAlgebra.lift_single,
    Algebra.smul_def, map_one, one_mul]
  rfl

/-- On `𝔾_m` over a nontrivial ring, `t ∉ G(O)`. -/
theorem tPow_gm_not_mem_range [Nontrivial k] :
    tPow k (LaurentPolynomial k) (BialgHom.id k _) ∉
      (ArcGroup.toLoopGroup k (LaurentPolynomial k) k).range :=
  gm_not_mem_range k k _ (tPow_gm_apply k)

end Helpers

section RelativePosition

variable {k : Type u} [CommRing k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {R : Type u} [CommRing R] [Algebra k R]

/-- Characterisation (independence of choices): for any trivialisations `φ₁, φ₂` over `D` and
`g ∈ G(F)` with `φ₂ ∘ β = g ∘ φ₁` (that is, `g = φ₂ β φ₁⁻¹`), `Inv(β)` is the double coset of `g`.
Catalogue: rt-def-relative-position-two-torsors. -/
theorem relativePosition_eq_mk {E₁ E₂ : DiscTorsor.{u} k H R}
    (β : E₂.GenTriv →[LoopGroup k H R] E₁.GenTriv) (φ₁ : E₁.Triv) (φ₂ : E₂.Triv)
    (g : LoopGroup k H R) (hg : g • E₁.restrict φ₁ = β (E₂.restrict φ₂)) :
    DiscTorsor.relativePosition β = DoubleCoset.mk _ _ g := by
  unfold DiscTorsor.relativePosition
  obtain ⟨h₁, rfl⟩ : ∃ h, h • Classical.arbitrary E₁.Triv = φ₁ :=
    ⟨_, sdiv_smul φ₁ (Classical.arbitrary E₁.Triv)⟩
  obtain ⟨h₂, rfl⟩ : ∃ h, h • Classical.arbitrary E₂.Triv = φ₂ :=
    ⟨_, sdiv_smul φ₂ (Classical.arbitrary E₂.Triv)⟩
  rw [E₁.restrict_smul, E₂.restrict_smul, map_smul, smul_smul,
    ← sdiv_smul (β (E₂.restrict (Classical.arbitrary E₂.Triv)))
      (E₁.restrict (Classical.arbitrary E₁.Triv)), smul_smul] at hg
  have key := smul_right_cancel _ hg
  refine (DoubleCoset.eq _ _ _ _).2 ⟨_, MonoidHom.mem_range.2 ⟨h₂, rfl⟩, _,
    inv_mem (MonoidHom.mem_range.2 ⟨h₁, rfl⟩), ?_⟩
  rw [← key, mul_inv_cancel_right]

/-- Degenerate case: the identity of `E|_{D*}` has the trivial relative position `G(O)·1·G(O)`.
Catalogue: rt-def-relative-position-two-torsors. -/
theorem relativePosition_id (E : DiscTorsor.{u} k H R) :
    DiscTorsor.relativePosition
        (MulActionHom.id (LoopGroup k H R) : E.GenTriv →[LoopGroup k H R] E.GenTriv) =
      DoubleCoset.mk _ _ 1 :=
  relativePosition_eq_mk _ (Classical.arbitrary E.Triv) (Classical.arbitrary E.Triv) 1
    (one_smul _ _)

/-- The automorphism `c ∈ G(F)` of the trivial torsor `E⁰|_{D*}` has relative position
`G(O) c G(O)`; for `c = t^λ` this is the class of `λ`.
Catalogue: rt-def-relative-position-two-torsors. -/
theorem relativePosition_rightMul (c : LoopGroup k H R) :
    DiscTorsor.relativePosition (E₁ := trivialTorsor k H R) (E₂ := trivialTorsor k H R)
      (rightMul k H R c) = DoubleCoset.mk _ _ c :=
  relativePosition_eq_mk _ (1 : ArcGroup k H R) (1 : ArcGroup k H R) c (by
    show c * ArcGroup.toLoopGroup k H R 1 = ArcGroup.toLoopGroup k H R 1 * c
    rw [map_one, mul_one, one_mul])

/-- Non-instance: on `𝔾_m` over a nontrivial ring, the modification of `E⁰` by `t` has a
relative position different from that of the identity (`Inv` sees `β`, not just the torsors).
Catalogue: rt-def-relative-position-two-torsors. -/
theorem relativePosition_gm_ne (k : Type u) [CommRing k] [Nontrivial k] :
    DiscTorsor.relativePosition (E₁ := trivialTorsor k (LaurentPolynomial k) k)
        (E₂ := trivialTorsor k (LaurentPolynomial k) k)
        (rightMul k _ k (tPow k (LaurentPolynomial k) (BialgHom.id k _))) ≠
      DiscTorsor.relativePosition (E₁ := trivialTorsor k (LaurentPolynomial k) k)
        (E₂ := trivialTorsor k (LaurentPolynomial k) k) (MulActionHom.id _) := by
  rw [relativePosition_rightMul, relativePosition_id]
  intro h
  obtain ⟨x, hx, y, hy, hxy⟩ := (DoubleCoset.eq _ _ _ _).1 h.symm
  rw [mul_one] at hxy
  refine tPow_gm_not_mem_range k ?_
  rw [hxy]
  exact mul_mem hx hy

end RelativePosition

section BaseChange

section Induced

variable {G G' : Type*} [Group G] [Group G'] {f : G →* G'} {P : Type*} [Torsor G P]

/-- `[1, g • p] = f g • [1, p]` in the induced torsor. -/
theorem induced_of_smul (g : G) (p : P) :
    (DiscTorsor.Induced.of (g • p) : DiscTorsor.Induced f P) = f g • DiscTorsor.Induced.of p :=
  DiscTorsor.Induced.ext (funext fun q => by
    change (f (q /ₛ (g • p)))⁻¹ = f g * (f (q /ₛ p))⁻¹
    rw [sdiv_smul_eq_sdiv_div, map_div, inv_div, div_eq_mul_inv])

/-- The map of induced torsors along an equivariant `m` and a commuting square sends `[1, p]` to
`[1, m p]`. -/
theorem induced_map_of {K K' : Type*} [Group K] [Group K'] {f' : K →* K'} {Q : Type*}
    [Torsor K Q] (ι : G →* K) (ι' : G' →* K') (m : P → Q)
    (hm : ∀ (g : G) (p : P), m (g • p) = ι g • m p) (hsq : ∀ g, ι' (f g) = f' (ι g)) (p : P) :
    DiscTorsor.Induced.map (f' := f') ι' m (DiscTorsor.Induced.of (f := f) p) =
      DiscTorsor.Induced.of (m p) :=
  DiscTorsor.Induced.ext (funext fun q => by
    have hp : m (Classical.arbitrary P) = ι (Classical.arbitrary P /ₛ p) • m p := by
      rw [← hm, sdiv_smul]
    change ι' (f (Classical.arbitrary P /ₛ p))⁻¹ * (f' (q /ₛ m (Classical.arbitrary P)))⁻¹ =
      (f' (q /ₛ m p))⁻¹
    rw [hp, sdiv_smul_eq_sdiv_div, map_inv, hsq, map_div, inv_div, div_eq_mul_inv,
      inv_mul_cancel_left])

/-- The image `[1, p]` takes the value `1` at `p`. -/
theorem induced_of_toFun_self (p : P) :
    (DiscTorsor.Induced.of p : DiscTorsor.Induced f P).toFun p = 1 := by
  change (f (p /ₛ p))⁻¹ = 1
  rw [sdiv_self, map_one, inv_one]

/-- The image `[1, p]` takes the value `(f g)⁻¹` at `g • p`. -/
theorem induced_of_toFun_smul (g : G) (p : P) :
    (DiscTorsor.Induced.of p : DiscTorsor.Induced f P).toFun (g • p) = (f g)⁻¹ := by
  rw [DiscTorsor.Induced.toFun_smul, induced_of_toFun_self, one_mul]
  rfl

/-- Every point of the induced torsor is a multiple of `[1, p]`, by its value at `p`: this is
where the equivariance of the maps `ψ` is used. -/
theorem induced_eq_smul_of (ψ : DiscTorsor.Induced f P) (p : P) :
    ψ.toFun p • DiscTorsor.Induced.of p = ψ :=
  DiscTorsor.Induced.ext (funext fun q => by
    change ψ.toFun p * (f (q /ₛ p))⁻¹ = ψ.toFun q
    conv_rhs => rw [← sdiv_smul q p, ψ.toFun_smul]
    rfl)

/-- The induced torsor is a principal homogeneous space of `G'`: for each `p` the orbit map of
`[1, p]` is a bijection of `G'` onto it. -/
theorem induced_bijective_smul_of (p : P) :
    Function.Bijective fun g' : G' => g' • (DiscTorsor.Induced.of p : DiscTorsor.Induced f P) := by
  refine ⟨fun a b h => ?_, fun ψ => ⟨ψ.toFun p, induced_eq_smul_of ψ p⟩⟩
  have h' := congrArg (fun ψ : DiscTorsor.Induced f P => ψ.toFun p) h
  change a * (DiscTorsor.Induced.of p : DiscTorsor.Induced f P).toFun p =
    b * (DiscTorsor.Induced.of p : DiscTorsor.Induced f P).toFun p at h'
  rwa [induced_of_toFun_self, mul_one, mul_one] at h'

end Induced

variable {k : Type u} [CommRing k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {R : Type u} [CommRing R] [Algebra k R] {R' : Type u} [CommRing R'] [Algebra k R']

/-- Base change along `R → R'` commutes with `G(O) ⊆ G(F)`. -/
theorem toLoopGroup_arcGroupMap (φ : R →ₐ[k] R') (a : ArcGroup k H R) :
    ArcGroup.toLoopGroup k H R' (ArcGroup.map k H φ a) =
      LoopGroup.map k H φ (ArcGroup.toLoopGroup k H R a) :=
  Units.ext (WithConv.ofConv_injective (AlgHom.ext fun h => by
    ext n
    change (HahnSeries.ofPowerSeries ℤ R' (PowerSeries.map (φ : R →+* R')
      ((a : WithConv (H →ₐ[k] PowerSeries R)).ofConv h))).coeff n =
      ((HahnSeries.ofPowerSeries ℤ R ((a : WithConv (H →ₐ[k] PowerSeries R)).ofConv h)).map
        (φ : R →+* R')).coeff n
    rw [HahnSeries.map_coeff, PowerSeries.coeff_coe, PowerSeries.coeff_coe]
    split_ifs <;> simp [PowerSeries.coeff_map]))

/-- A position element of `β` maps to one of its base change. -/
theorem baseChange_smul_restrict (φ : R →ₐ[k] R') {E₁ E₂ : DiscTorsor.{u} k H R}
    (β : E₂.GenTriv →[LoopGroup k H R] E₁.GenTriv) (φ₁ : E₁.Triv) (φ₂ : E₂.Triv)
    (g : LoopGroup k H R) (hg : g • E₁.restrict φ₁ = β (E₂.restrict φ₂)) :
    LoopGroup.map k H φ g • (E₁.baseChange φ).restrict (DiscTorsor.Induced.of φ₁) =
      DiscTorsor.baseChangeHom φ β ((E₂.baseChange φ).restrict (DiscTorsor.Induced.of φ₂)) := by
  change _ • DiscTorsor.Induced.map _ E₁.restrict (DiscTorsor.Induced.of φ₁) =
    DiscTorsor.Induced.map (MonoidHom.id _) β
      (DiscTorsor.Induced.map _ E₂.restrict (DiscTorsor.Induced.of φ₂))
  rw [induced_map_of (ArcGroup.toLoopGroup k H R) _ _ E₁.restrict_smul
      (toLoopGroup_arcGroupMap φ),
    induced_map_of (ArcGroup.toLoopGroup k H R) _ _ E₂.restrict_smul (toLoopGroup_arcGroupMap φ)]
  refine ((induced_of_smul (f := LoopGroup.map k H φ) g (E₁.restrict φ₁)).symm.trans ?_).trans
    (induced_map_of (MonoidHom.id _) (MonoidHom.id (LoopGroup k H R')) β
      (fun g p => map_smul β g p)
      (fun _ => rfl) _).symm
  rw [hg]

/-- Characterisation (base change): if `φ₂ ∘ β = g ∘ φ₁`, then `Inv(β_{R'})` is the double coset
of the image of `g` in `G(R'((t)))`.
Catalogue: rt-def-relative-position-two-torsors. -/
theorem relativePosition_baseChangeHom_eq_mk (φ : R →ₐ[k] R') {E₁ E₂ : DiscTorsor.{u} k H R}
    (β : E₂.GenTriv →[LoopGroup k H R] E₁.GenTriv) (φ₁ : E₁.Triv) (φ₂ : E₂.Triv)
    (g : LoopGroup k H R) (hg : g • E₁.restrict φ₁ = β (E₂.restrict φ₂)) :
    DiscTorsor.relativePosition (DiscTorsor.baseChangeHom φ β) =
      DoubleCoset.mk _ _ (LoopGroup.map k H φ g) :=
  relativePosition_eq_mk _ _ _ _ (baseChange_smul_restrict φ β φ₁ φ₂ g hg)

/-- Characterisation (fibrewise): if `φ₂ ∘ β = g ∘ φ₁`, then `Inv_x(β)` is the double coset of the
image of `g` in `G(K̄((t)))`, where `K̄` is a field over the residue field `k(x)` and `g` is
mapped along the scalar-tower algebra map.
Catalogue: rt-def-relative-position-two-torsors. -/
theorem relativePositionAt_eq_mk {E₁ E₂ : DiscTorsor.{u} k H R}
    (β : E₂.GenTriv →[LoopGroup k H R] E₁.GenTriv) (φ₁ : E₁.Triv) (φ₂ : E₂.Triv)
    (g : LoopGroup k H R) (hg : g • E₁.restrict φ₁ = β (E₂.restrict φ₂)) (x : PrimeSpectrum R) :
    DiscTorsor.relativePositionAt β x = DoubleCoset.mk _ _
      (LoopGroup.map k H (IsScalarTower.toAlgHom k x.asIdeal.ResidueField
        (AlgebraicClosure x.asIdeal.ResidueField))
        (LoopGroup.map k H (IsScalarTower.toAlgHom k R x.asIdeal.ResidueField) g)) :=
  relativePosition_baseChangeHom_eq_mk _ _ _ _ _ (baseChange_smul_restrict _ β φ₁ φ₂ g hg)

/-- Test (fibrewise): the automorphism `c ∈ G(F)` of `E⁰|_{D*_R}` has `Inv_x` the double coset
of the image of `c` over the algebraic closure of `k(x)`.
Catalogue: rt-def-relative-position-two-torsors. -/
theorem relativePositionAt_rightMul (c : LoopGroup k H R) (x : PrimeSpectrum R) :
    DiscTorsor.relativePositionAt (E₁ := trivialTorsor k H R) (E₂ := trivialTorsor k H R)
      (rightMul k H R c) x = DoubleCoset.mk _ _
      (LoopGroup.map k H (IsScalarTower.toAlgHom k x.asIdeal.ResidueField
        (AlgebraicClosure x.asIdeal.ResidueField))
        (LoopGroup.map k H (IsScalarTower.toAlgHom k R x.asIdeal.ResidueField) c)) :=
  relativePositionAt_eq_mk _ (1 : ArcGroup k H R) (1 : ArcGroup k H R) c (by
    show c * ArcGroup.toLoopGroup k H R 1 = ArcGroup.toLoopGroup k H R 1 * c
    rw [map_one, mul_one, one_mul]) x

/-- Degenerate case (fibrewise): the identity of `E|_{D*_R}` has trivial `Inv_x`.
Catalogue: rt-def-relative-position-two-torsors. -/
theorem relativePositionAt_id (E : DiscTorsor.{u} k H R) (x : PrimeSpectrum R) :
    DiscTorsor.relativePositionAt
        (MulActionHom.id (LoopGroup k H R) : E.GenTriv →[LoopGroup k H R] E.GenTriv) x =
      DoubleCoset.mk _ _ 1 := by
  rw [relativePositionAt_eq_mk _ (Classical.arbitrary E.Triv) (Classical.arbitrary E.Triv) 1
    (one_smul _ _), map_one, map_one]

/-- Non-instance (fibrewise): on `𝔾_m` over a nontrivial ring `k`, at every `x ∈ Spec k` the
modification of `E⁰` by `t` has `Inv_x` different from that of the identity.
Catalogue: rt-def-relative-position-two-torsors. -/
theorem relativePositionAt_gm_ne (k : Type u) [CommRing k] [Nontrivial k]
    (x : PrimeSpectrum k) :
    DiscTorsor.relativePositionAt (E₁ := trivialTorsor k (LaurentPolynomial k) k)
        (E₂ := trivialTorsor k (LaurentPolynomial k) k)
        (rightMul k _ k (tPow k (LaurentPolynomial k) (BialgHom.id k _))) x ≠
      DiscTorsor.relativePositionAt (E₁ := trivialTorsor k (LaurentPolynomial k) k)
        (E₂ := trivialTorsor k (LaurentPolynomial k) k) (MulActionHom.id _) x := by
  rw [relativePositionAt_rightMul, relativePositionAt_id]
  intro h
  obtain ⟨a, ha, b, hb, hab⟩ := (DoubleCoset.eq _ _ _ _).1 h.symm
  rw [mul_one] at hab
  refine gm_not_mem_range k (AlgebraicClosure x.asIdeal.ResidueField) _ ?_
    (hab ▸ mul_mem ha hb)
  change ((((tPow k (LaurentPolynomial k) (BialgHom.id k _) : LoopGroup k _ k) :
    WithConv (LaurentPolynomial k →ₐ[k] LaurentSeries k)).ofConv (LaurentPolynomial.T 1)).map
      (algebraMap k x.asIdeal.ResidueField)).map
        (algebraMap x.asIdeal.ResidueField (AlgebraicClosure x.asIdeal.ResidueField)) = _
  rw [tPow_gm_apply]
  ext n
  simp only [HahnSeries.map_coeff, HahnSeries.coeff_single]
  split_ifs <;> simp

end BaseChange

section OppositeCell

/-- Characterisation (easiest instance): `t^λ G(O)` lies in `Gr^λ`.
Catalogue: rt-def-opposite-schubert-cell. -/
theorem tPow_mem_oppositeSchubertCell (k : Type u) [CommRing k] (H : Type u) [CommRing H]
    [HopfAlgebra k H] (lam : H →ₐc[k] LaurentPolynomial k) :
    (QuotientGroup.mk (tPow k H lam) : AffineGrassmannian k H k) ∈ oppositeSchubertCell k H lam :=
  ⟨1, by dsimp only; rw [map_one, one_mul]⟩

/-- `(4 : (ℤ/4)[s]) = 0`. -/
theorem four_eq_zero : (4 : Polynomial (ZMod 4)) = 0 := by
  rw [← map_ofNat Polynomial.C 4, show (4 : ZMod 4) = 0 by decide, map_zero]

/-- The unit `1 + 2s` of `(ℤ/4)[s]`, its own inverse. -/
def unitZ4 : (Polynomial (ZMod 4))ˣ where
  val := 1 + 2 * Polynomial.X
  inv := 1 + 2 * Polynomial.X
  val_inv := by linear_combination (Polynomial.X + Polynomial.X ^ 2) * four_eq_zero
  inv_val := by linear_combination (Polynomial.X + Polynomial.X ^ 2) * four_eq_zero

/-- The map `(ℤ/4)[T, T⁻¹] → (ℤ/4)[s]`, `T ↦ 1 + 2s`. -/
def liftZ4 : LaurentPolynomial (ZMod 4) →ₐ[ZMod 4] Polynomial (ZMod 4) :=
  AddMonoidAlgebra.lift (ZMod 4) (Polynomial (ZMod 4)) ℤ
    ((Units.coeHom _).comp (zpowersHom _ unitZ4))

/-- `liftZ4 T = 1 + 2s`. -/
theorem liftZ4_T : liftZ4 (LaurentPolynomial.T 1) = 1 + 2 * Polynomial.X := by
  rw [liftZ4, LaurentPolynomial.T, AddMonoidAlgebra.lift_single, one_smul, MonoidHom.comp_apply,
    zpowersHom_apply, toAdd_ofAdd, zpow_one, Units.coeHom_apply]
  rfl

/-- The point `1 + 2t⁻¹` of `𝔾_m(k[t⁻¹])`, `k = ℤ/4`. -/
def gZ4 : NegativeLoopGroup (ZMod 4) (LaurentPolynomial (ZMod 4)) (ZMod 4) :=
  Points.ofAlgHom _ _ liftZ4

/-- Non-instance: `Gr^0` is not the `G(O)`-orbit of the base point. For `𝔾_m` over `ℤ/4`, the
point `(1 + 2t⁻¹) G(O)` of `L⁻G · 1` is not the base point (`1 + 2t⁻¹ ∉ (ℤ/4)[[t]]`).
Catalogue: rt-def-opposite-schubert-cell. -/
theorem oppositeSchubertCell_trivial_ne_singleton :
    oppositeSchubertCell (ZMod 4) (LaurentPolynomial (ZMod 4))
        (trivialCocharacter (ZMod 4) (LaurentPolynomial (ZMod 4))) ≠
      {(QuotientGroup.mk 1 :
        AffineGrassmannian (ZMod 4) (LaurentPolynomial (ZMod 4)) (ZMod 4))} := by
  intro h
  have hmem : (QuotientGroup.mk (NegativeLoopGroup.toLoopGroup _ _ gZ4 *
      tPow _ _ (trivialCocharacter (ZMod 4) (LaurentPolynomial (ZMod 4)))) :
        AffineGrassmannian (ZMod 4) (LaurentPolynomial (ZMod 4)) (ZMod 4)) ∈
      oppositeSchubertCell (ZMod 4) (LaurentPolynomial (ZMod 4))
        (trivialCocharacter (ZMod 4) (LaurentPolynomial (ZMod 4))) := ⟨gZ4, rfl⟩
  rw [h, Set.mem_singleton_iff, tPow_trivial, mul_one] at hmem
  obtain ⟨a, ha⟩ := MonoidHom.mem_range.1 (QuotientGroup.eq.1 hmem)
  have ha' : ArcGroup.toLoopGroup _ _ _ a⁻¹ = NegativeLoopGroup.toLoopGroup _ _ gZ4 := by
    rw [map_inv, ha, mul_one, inv_inv]
  have hT := congrArg (fun u : LoopGroup (ZMod 4) (LaurentPolynomial (ZMod 4)) (ZMod 4) =>
    ((u : WithConv (LaurentPolynomial (ZMod 4) →ₐ[ZMod 4] LaurentSeries (ZMod 4)))
      (LaurentPolynomial.T 1)).coeff (-1)) ha'
  change (HahnSeries.ofPowerSeries ℤ (ZMod 4)
      (((a⁻¹ : ArcGroup (ZMod 4) (LaurentPolynomial (ZMod 4)) (ZMod 4)) :
        WithConv (LaurentPolynomial (ZMod 4) →ₐ[ZMod 4] PowerSeries (ZMod 4)))
          (LaurentPolynomial.T 1))).coeff (-1) =
    (Polynomial.aeval (HahnSeries.single (-1 : ℤ) (1 : ZMod 4) : LaurentSeries (ZMod 4))
      (liftZ4 (LaurentPolynomial.T 1))).coeff (-1) at hT
  rw [PowerSeries.coeff_coe, if_pos (by decide), liftZ4_T, map_add, map_one, map_mul,
    map_ofNat, Polynomial.aeval_X, two_mul, HahnSeries.coeff_add, HahnSeries.coeff_add,
    HahnSeries.coeff_one, HahnSeries.coeff_single_same, if_neg (by decide : (-1 : ℤ) ≠ 0),
    zero_add] at hT
  exact absurd hT (by decide)

/-- Non-instance: `Gr^0 ≠ Gr_G`. For `𝔾_m` over a field, `t G(O) ∉ L⁻G · 1`: the units of
`k[t⁻¹]` are constants, and `t ∉ k^× · k[[t]]^×`.
Catalogue: rt-def-opposite-schubert-cell. -/
theorem tPow_gm_not_mem_oppositeSchubertCell_trivial (k : Type u) [Field k] :
    (QuotientGroup.mk (tPow k (LaurentPolynomial k) (BialgHom.id k _)) :
        AffineGrassmannian k (LaurentPolynomial k) k) ∉
      oppositeSchubertCell k (LaurentPolynomial k) (trivialCocharacter k _) := by
  rintro ⟨g, hg⟩
  dsimp only at hg
  rw [tPow_trivial, mul_one] at hg
  obtain ⟨a, ha⟩ := MonoidHom.mem_range.1 (QuotientGroup.eq.1 hg)
  have ht : tPow k (LaurentPolynomial k) (BialgHom.id k _) =
      NegativeLoopGroup.toLoopGroup k _ g * ArcGroup.toLoopGroup k _ k a := by
    rw [ha, mul_inv_cancel_left]
  have hT := congrArg (fun u : LoopGroup k (LaurentPolynomial k) k =>
    (u : WithConv (LaurentPolynomial k →ₐ[k] LaurentSeries k)) (LaurentPolynomial.T 1)) ht
  rw [gm_mul_apply] at hT
  obtain ⟨r, hr, hrp⟩ := Polynomial.isUnit_iff.1 (gm_isUnit_apply k g)
  have hq := gm_isUnit_apply k a
  change LaurentPolynomial.toLaurentSeriesAlgHom k (LaurentPolynomial.T 1) =
    Polynomial.aeval (HahnSeries.single (-1 : ℤ) (1 : k) : LaurentSeries k)
      ((g : WithConv (LaurentPolynomial k →ₐ[k] Polynomial k)) (LaurentPolynomial.T 1)) *
    HahnSeries.ofPowerSeries ℤ k
      ((a : WithConv (LaurentPolynomial k →ₐ[k] PowerSeries k)) (LaurentPolynomial.T 1)) at hT
  rw [← hrp, Polynomial.aeval_C, HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply,
    Algebra.algebraMap_self, RingHom.id_apply, ← map_mul] at hT
  have h0 := congrArg (fun x : LaurentSeries k => x.coeff 0) hT
  have hL : (LaurentPolynomial.toLaurentSeriesAlgHom k (LaurentPolynomial.T 1)).coeff 0 = 0 := by
    rw [LaurentPolynomial.toLaurentSeriesAlgHom, LaurentPolynomial.T, AddMonoidAlgebra.lift_single,
      Algebra.smul_def, map_one, one_mul]
    exact HahnSeries.coeff_single_of_ne (by decide)
  have hR := HahnSeries.ofPowerSeries_apply_coeff (Γ := ℤ) (PowerSeries.C r *
    (a : WithConv (LaurentPolynomial k →ₐ[k] PowerSeries k)) (LaurentPolynomial.T 1)) 0
  rw [Nat.cast_zero, PowerSeries.coeff_C_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply] at hR
  rw [hL, hR] at h0
  exact mul_ne_zero hr.ne_zero (hq.map PowerSeries.constantCoeff).ne_zero h0.symm

/-- Characterisation (easiest instance), at every `k`-algebra `R`: `t^λ G(R[[t]])` lies in
`Gr^λ(R)`.
Catalogue: rt-def-opposite-schubert-cell. -/
theorem tPow_mem_oppositeSchubertCellOver (k : Type u) [CommRing k] (H : Type u) [CommRing H]
    [HopfAlgebra k H] (R : Type u) [CommRing R] [Algebra k R] (lam : H →ₐc[k] LaurentPolynomial k) :
    (QuotientGroup.mk (LoopGroup.map k H (Algebra.ofId k R) (tPow k H lam)) :
      AffineGrassmannian k H R) ∈ oppositeSchubertCellOver k H R lam :=
  ⟨1, by dsimp only; rw [map_one, one_mul]⟩

/-- Special case `R = k`: the `k`-points of `Gr^λ` are `oppositeSchubertCell`.
Catalogue: rt-def-opposite-schubert-cell. -/
theorem oppositeSchubertCellOver_self (k : Type u) [CommRing k] (H : Type u) [CommRing H]
    [HopfAlgebra k H] (lam : H →ₐc[k] LaurentPolynomial k) :
    oppositeSchubertCellOver k H k lam = oppositeSchubertCell k H lam := by
  have hmap : ∀ x : LoopGroup k H k, LoopGroup.map k H (Algebra.ofId k k) x = x := fun _ =>
    Units.ext (WithConv.ofConv_injective (AlgHom.ext fun _ =>
      HahnSeries.ext (funext fun _ => rfl)))
  unfold oppositeSchubertCellOver oppositeSchubertCell
  rw [hmap]
  rfl

/-- The map `ℤ[T, T⁻¹] → (ℤ/4)[s]`, `T ↦ 1 + 2s`, of `ℤ`-algebras. -/
def liftIntZ4 : LaurentPolynomial ℤ →ₐ[ℤ] Polynomial (ZMod 4) :=
  AddMonoidAlgebra.lift ℤ (Polynomial (ZMod 4)) ℤ ((Units.coeHom _).comp (zpowersHom _ unitZ4))

/-- `liftIntZ4 T = 1 + 2s`. -/
theorem liftIntZ4_T : liftIntZ4 (LaurentPolynomial.T 1) = 1 + 2 * Polynomial.X := by
  rw [liftIntZ4, LaurentPolynomial.T, AddMonoidAlgebra.lift_single, one_smul,
    MonoidHom.comp_apply, zpowersHom_apply, toAdd_ofAdd, zpow_one, Units.coeHom_apply]
  rfl

/-- Non-instance at a ring that is not the base: for `𝔾_m` over `k = ℤ` and `R = ℤ/4`, the cell
`Gr^0(R)` has a point other than the base point, `(1 + 2t⁻¹) G(R[[t]])` (`1 + 2s` is a unit of
`R[s]`, and `1 + 2t⁻¹ ∉ R[[t]]`). The image of `L⁻G(ℤ)` (the constants `±1`) gives the base
point alone.
Catalogue: rt-def-opposite-schubert-cell. -/
theorem oppositeSchubertCellOver_int_zmod4_exists_ne :
    ∃ x ∈ oppositeSchubertCellOver ℤ (LaurentPolynomial ℤ) (ZMod 4)
        ((Bialgebra.unitBialgHom ℤ _).comp (Bialgebra.counitBialgHom ℤ (LaurentPolynomial ℤ))),
      x ≠ (QuotientGroup.mk 1 : AffineGrassmannian ℤ (LaurentPolynomial ℤ) (ZMod 4)) := by
  refine ⟨_, ⟨Points.ofAlgHom _ _ liftIntZ4, rfl⟩, fun h => ?_⟩
  have h0 : tPow ℤ (LaurentPolynomial ℤ)
      ((Bialgebra.unitBialgHom ℤ _).comp (Bialgebra.counitBialgHom ℤ (LaurentPolynomial ℤ))) = 1 :=
    tPow_trivial ℤ (LaurentPolynomial ℤ)
  dsimp only at h
  rw [h0, map_one, mul_one] at h
  obtain ⟨a, ha⟩ := MonoidHom.mem_range.1 (QuotientGroup.eq.1 h)
  have ha' : ArcGroup.toLoopGroup _ _ _ a⁻¹ =
      NegativeLoopGroup.toLoopGroupOver ℤ (LaurentPolynomial ℤ) (ZMod 4)
        (Points.ofAlgHom _ _ liftIntZ4) := by
    rw [map_inv, ha, mul_one, inv_inv]
  have hT := congrArg (fun u : LoopGroup ℤ (LaurentPolynomial ℤ) (ZMod 4) =>
    ((u : WithConv (LaurentPolynomial ℤ →ₐ[ℤ] LaurentSeries (ZMod 4)))
      (LaurentPolynomial.T 1)).coeff (-1)) ha'
  change (HahnSeries.ofPowerSeries ℤ (ZMod 4)
      (((a⁻¹ : ArcGroup ℤ (LaurentPolynomial ℤ) (ZMod 4)) :
        WithConv (LaurentPolynomial ℤ →ₐ[ℤ] PowerSeries (ZMod 4)))
          (LaurentPolynomial.T 1))).coeff (-1) =
    (Polynomial.aeval (HahnSeries.single (-1 : ℤ) (1 : ZMod 4) : LaurentSeries (ZMod 4))
      (liftIntZ4 (LaurentPolynomial.T 1))).coeff (-1) at hT
  rw [PowerSeries.coeff_coe, if_pos (by decide), liftIntZ4_T, map_add, map_one, map_mul,
    map_ofNat, Polynomial.aeval_X, two_mul, HahnSeries.coeff_add, HahnSeries.coeff_add,
    HahnSeries.coeff_one, HahnSeries.coeff_single_same, if_neg (by decide : (-1 : ℤ) ≠ 0),
    zero_add] at hT
  exact absurd hT (by decide)

end OppositeCell

end AffineGrassmannianSchubertSanity

namespace AffineGrassmannianSchubertSanity

section Inhabitants

/-- The algebraically closed base field `K = AlgebraicClosure ℚ`. -/
abbrev K : Type := AlgebraicClosure ℚ

/-- The trivial `𝔾_m`-torsor `E⁰` on the disc `D = Spec K[[t]]`, `K = AlgebraicClosure ℚ`: its
trivialisations over `D` are `G(O) ≅ K[[t]]ˣ` and over `D*` are `G(F) ≅ K((t))ˣ`, each a torsor
over itself, with restriction the inclusion `G(O) ⊆ G(F)`.
See more: zhu-intro-affine-grassmannians, §2.1, unnumbered (p. 23), where the trivial torsor `E⁰`
is introduced for a general `G`; the choice `G = 𝔾_m`, `k = AlgebraicClosure ℚ` is ours.
Every `DiscTorsor` is isomorphic to the trivial one of its `G`; here `Triv` is the group acting
on itself and `G` is commutative. -/
def gmTrivialDiscTorsor : DiscTorsor.{0} K (LaurentPolynomial K) K where
  Triv := ArcGroup K (LaurentPolynomial K) K
  GenTriv := LoopGroup K (LaurentPolynomial K) K
  restrict := ArcGroup.toLoopGroup K (LaurentPolynomial K) K
  restrict_smul g φ := map_mul _ g φ

/-- Unfolding: `gmTrivialDiscTorsor` is the trivial torsor `E⁰`, for `G = 𝔾_m` over `K = AlgebraicClosure ℚ`; its restriction is the inclusion
`G(O) ⊆ G(F)`. -/
theorem gmTrivialDiscTorsor_eq :
    gmTrivialDiscTorsor = trivialTorsor K (LaurentPolynomial K) K ∧
      ∀ φ : ArcGroup K (LaurentPolynomial K) K,
        gmTrivialDiscTorsor.restrict φ = ArcGroup.toLoopGroup K (LaurentPolynomial K) K φ :=
  ⟨rfl, fun _ => rfl⟩

/-- Well-definedness of `Inv`: the general lemma `relativePosition_eq_mk` specialised to
`gmTrivialDiscTorsor`. It holds for every `DiscTorsor`, the degenerate one included; the check
specific to this example is `gmTrivialDiscTorsor_relativePosition_tPow_ne`. Since `𝔾_m` is
commutative, left and right multiplication coincide here: for an automorphism `β` of
`E⁰|_{D*}` and any trivialisations `φ₁, φ₂`, the element `g` with `φ₂ ∘ β = g ∘ φ₁` has the
same double coset `Inv(β)`; different choices change it by `G(O)` on either side.
See more: zhu-intro-affine-grassmannians, §2.1, unnumbered (p. 23). -/
theorem gmTrivialDiscTorsor_relativePosition_eq_mk
    (β : gmTrivialDiscTorsor.GenTriv →[LoopGroup K (LaurentPolynomial K) K]
      gmTrivialDiscTorsor.GenTriv)
    (φ₁ φ₂ : gmTrivialDiscTorsor.Triv) (g : LoopGroup K (LaurentPolynomial K) K)
    (hg : g • gmTrivialDiscTorsor.restrict φ₁ = β (gmTrivialDiscTorsor.restrict φ₂)) :
    DiscTorsor.relativePosition β = DoubleCoset.mk _ _ g :=
  relativePosition_eq_mk β φ₁ φ₂ g hg

/-- At `gmTrivialDiscTorsor`, the modification by `t` has a relative position different from
that of the identity: `Inv(t) ≠ Inv(id)`. -/
theorem gmTrivialDiscTorsor_relativePosition_tPow_ne :
    DiscTorsor.relativePosition (E₁ := gmTrivialDiscTorsor) (E₂ := gmTrivialDiscTorsor)
        (rightMul K _ K (tPow K (LaurentPolynomial K) (BialgHom.id K _))) ≠
      DiscTorsor.relativePosition (E₁ := gmTrivialDiscTorsor) (E₂ := gmTrivialDiscTorsor)
        (MulActionHom.id _) :=
  relativePosition_gm_ne K

/-- Non-degeneracy: the restriction of trivialisations of `gmTrivialDiscTorsor` from `D` to `D*`
is not onto; the generic trivialisation `t` does not extend over `D`. -/
theorem gmTrivialDiscTorsor_restrict_not_surjective :
    ¬ Function.Surjective gmTrivialDiscTorsor.restrict := by
  intro h
  obtain ⟨a, ha⟩ :=
    h (_root_.AlgebraicGeometry.AffineGrassmannian.tPow K (LaurentPolynomial K) (BialgHom.id K _))
  exact tPow_gm_not_mem_range K ⟨a, ha⟩

/-- The degenerate disc torsor: the trivial torsor for the trivial group `G = Spec K` (Hopf
algebra `K` itself), where `G(O) = G(F) = 1` and every clause holds trivially (both groups are
one-point). -/
def trivialGroupDiscTorsor : DiscTorsor.{0} K K K :=
  trivialTorsor K K K

/-- For the trivial group every point `G(R)` is the identity: `K`-algebra maps out of `K` are
unique. -/
theorem trivialGroup_points_eq_one {A : Type} [CommRing A] [Algebra K A]
    (x : HopfAlgebra.Points K K A) : x = 1 :=
  Units.ext (WithConv.ofConv_injective (Subsingleton.elim _ _))

/-- Separation from the degenerate term: the restriction of `trivialGroupDiscTorsor` is onto
(`G(O) = G(F) = 1`), that of `gmTrivialDiscTorsor` is not. -/
theorem gmTrivialDiscTorsor_separation :
    Function.Surjective trivialGroupDiscTorsor.restrict ∧
      ¬ Function.Surjective gmTrivialDiscTorsor.restrict :=
  ⟨fun y => ⟨(1 : ArcGroup K K K),
      (trivialGroup_points_eq_one _).trans (trivialGroup_points_eq_one y).symm⟩,
    gmTrivialDiscTorsor_restrict_not_surjective⟩

/-- The coefficientwise base change of arcs `G(ℚ[[t]]) → G(ℚ̄[[t]])` for `G = 𝔾_m`. -/
abbrev arcBaseChange :
    ArcGroup ℚ (LaurentPolynomial ℚ) ℚ →* ArcGroup ℚ (LaurentPolynomial ℚ) K :=
  ArcGroup.map ℚ (LaurentPolynomial ℚ) (Algebra.ofId ℚ K)

/-- The trivialisation `[1, 1]` of the base change to `D_K`, `K = AlgebraicClosure ℚ`, of the
trivial `𝔾_m`-torsor on `D_ℚ`: a point of the torsor induced from `G(ℚ[[t]])` (acting on itself)
along `G(ℚ[[t]]) → G(K[[t]])`, the map `q ↦ (q⁻¹)_K`.
See more: zhu-intro-affine-grassmannians, Remark 2.1.3 (p. 23), which describes the base change
of a torsor. The source does not write the induced torsor `G' ×^G P` and takes `K ⊇ k` with `k`
algebraically closed; here the source's `k` and `K` are both `ℚ`, and this file's `K` is the
source's `K̄`. The term is `Induced.of 1`; since the target is commutative, left and right
actions agree. -/
def gmBaseChangeTriv :
    DiscTorsor.Induced arcBaseChange (ArcGroup ℚ (LaurentPolynomial ℚ) ℚ) :=
  DiscTorsor.Induced.of 1

/-- Unfolding of `Induced.of 1`, used by `gmBaseChangeTriv_separation` (not evidence):
`gmBaseChangeTriv` is the map `q ↦ (q⁻¹)_K`, the trivialisation `[1, 1]` of
the base change. -/
theorem gmBaseChangeTriv_toFun (q : ArcGroup ℚ (LaurentPolynomial ℚ) ℚ) :
    gmBaseChangeTriv.toFun q = arcBaseChange q⁻¹ := by
  change (arcBaseChange (q /ₛ 1))⁻¹ = _
  rw [← map_inv, sdiv_eq_div, div_one]

/-- Unfolding (`rfl`, not evidence): the `Triv` of the base change to `D_K` of the trivial
torsor on `D_ℚ` is the type in which `gmBaseChangeTriv` lives. -/
theorem gmBaseChangeTriv_mem_baseChange :
    ((trivialTorsor ℚ (LaurentPolynomial ℚ) ℚ).baseChange (Algebra.ofId ℚ K)).Triv =
      DiscTorsor.Induced arcBaseChange (ArcGroup ℚ (LaurentPolynomial ℚ) ℚ) :=
  rfl

/-- At `gmBaseChangeTriv`, an instance of the helper `baseChange_smul_restrict` (true at
`Induced.of φ` for every `E`, `φ`): for the automorphism `c` of
`E⁰|_{D*_ℚ}`, the base change `β_K` to `K = AlgebraicClosure ℚ` satisfies `φ ∘ β_K = c_K ∘ φ` at
the trivialisation `φ = [1, 1]`, so the element of `G(K((t)))` it yields is `c_K`.
See more: zhu-intro-affine-grassmannians, §2.1, after Remark 2.1.3 (p. 24). -/
theorem gmBaseChangeTriv_smul_restrict (c : LoopGroup ℚ (LaurentPolynomial ℚ) ℚ) :
    LoopGroup.map ℚ (LaurentPolynomial ℚ) (Algebra.ofId ℚ K) c •
        ((trivialTorsor ℚ (LaurentPolynomial ℚ) ℚ).baseChange (Algebra.ofId ℚ K)).restrict
          gmBaseChangeTriv =
      DiscTorsor.baseChangeHom (Algebra.ofId ℚ K) (rightMul ℚ (LaurentPolynomial ℚ) ℚ c)
        (((trivialTorsor ℚ (LaurentPolynomial ℚ) ℚ).baseChange (Algebra.ofId ℚ K)).restrict
          gmBaseChangeTriv) :=
  baseChange_smul_restrict (E₁ := trivialTorsor ℚ (LaurentPolynomial ℚ) ℚ)
    (E₂ := trivialTorsor ℚ (LaurentPolynomial ℚ) ℚ) (Algebra.ofId ℚ K)
    (rightMul ℚ (LaurentPolynomial ℚ) ℚ c)
    (1 : ArcGroup ℚ (LaurentPolynomial ℚ) ℚ) (1 : ArcGroup ℚ (LaurentPolynomial ℚ) ℚ) c (by
      show c * ArcGroup.toLoopGroup ℚ _ ℚ 1 = ArcGroup.toLoopGroup ℚ _ ℚ 1 * c
      rw [map_one, mul_one, one_mul])

/-- Instance of `relativePosition_baseChangeHom_eq_mk` (true at every `E₁, E₂`) at the base
change of `E⁰`; the statement does not name `gmBaseChangeTriv`: `Inv(c_K)` over
`K = AlgebraicClosure ℚ` is the double coset of `c_K`.
See more: zhu-intro-affine-grassmannians, Remark 2.1.3 (p. 23). Independence of the choice of
`K̄` is not stated here. -/
theorem gmBaseChangeTriv_relativePosition (c : LoopGroup ℚ (LaurentPolynomial ℚ) ℚ) :
    DiscTorsor.relativePosition
        (E₁ := (trivialTorsor ℚ (LaurentPolynomial ℚ) ℚ).baseChange (Algebra.ofId ℚ K))
        (E₂ := (trivialTorsor ℚ (LaurentPolynomial ℚ) ℚ).baseChange (Algebra.ofId ℚ K))
        (DiscTorsor.baseChangeHom (Algebra.ofId ℚ K) (rightMul ℚ (LaurentPolynomial ℚ) ℚ c)) =
      DoubleCoset.mk _ _ (LoopGroup.map ℚ (LaurentPolynomial ℚ) (Algebra.ofId ℚ K) c) :=
  relativePosition_baseChangeHom_eq_mk (Algebra.ofId ℚ K) _
    (1 : ArcGroup ℚ (LaurentPolynomial ℚ) ℚ) (1 : ArcGroup ℚ (LaurentPolynomial ℚ) ℚ) c (by
      show c * ArcGroup.toLoopGroup ℚ _ ℚ 1 = ArcGroup.toLoopGroup ℚ _ ℚ 1 * c
      rw [map_one, mul_one, one_mul])

/-- The degenerate induced term: along the trivial homomorphism `G(ℚ[[t]]) → G(K[[t]])` the
constant map `1` satisfies the equivariance clause trivially (`f g = 1`). -/
def trivialInducedTriv :
    DiscTorsor.Induced
      (1 : ArcGroup ℚ (LaurentPolynomial ℚ) ℚ →* ArcGroup ℚ (LaurentPolynomial ℚ) K)
      (ArcGroup ℚ (LaurentPolynomial ℚ) ℚ) :=
  ⟨fun _ => 1, fun _ _ => by
    rw [DiscTorsor.inducedTwist, MonoidHom.one_apply, inv_one, mul_one]⟩

/-- Separation from the degenerate term: `trivialInducedTriv` is constant, while no point of
the torsor induced along `arcBaseChange` is (this clause holds of every term of that type: it
says `arcBaseChange twoArc ≠ 1`); at the constant arc `2⁻¹` `gmBaseChangeTriv` takes the
value `2 ≠ 1`. -/
theorem gmBaseChangeTriv_separation :
    (∀ q, trivialInducedTriv.toFun q = trivialInducedTriv.toFun 1) ∧
      gmBaseChangeTriv.toFun Canon.Models.GmArcPoint.twoArc⁻¹ ≠ gmBaseChangeTriv.toFun 1 := by
  refine ⟨fun _ => rfl, ?_⟩
  rw [gmBaseChangeTriv_toFun, gmBaseChangeTriv_toFun, inv_inv, inv_one, map_one]
  exact Canon.Models.GmArcPoint.pointsMap_twoArc_ne_one

/-- `gmBaseChangeTriv` inside its own torsor: the point `[1, 2]` of the torsor induced along
`arcBaseChange` is the translate of `gmBaseChangeTriv` by the image of the constant arc `2`, and
that translate is a point other than `gmBaseChangeTriv`. Both halves hold at every point
`Induced.of p` (`induced_of_smul`; free action): the content is `arcBaseChange twoArc ≠ 1`. -/
theorem gmBaseChangeTriv_of_twoArc :
    (DiscTorsor.Induced.of Canon.Models.GmArcPoint.twoArc :
        DiscTorsor.Induced arcBaseChange (ArcGroup ℚ (LaurentPolynomial ℚ) ℚ)) =
      arcBaseChange Canon.Models.GmArcPoint.twoArc • gmBaseChangeTriv ∧
    arcBaseChange Canon.Models.GmArcPoint.twoArc • gmBaseChangeTriv ≠ gmBaseChangeTriv := by
  refine ⟨?_, fun h => Canon.Models.GmArcPoint.pointsMap_twoArc_ne_one ?_⟩
  · have h1 := induced_of_smul (f := arcBaseChange) Canon.Models.GmArcPoint.twoArc
      (1 : ArcGroup ℚ (LaurentPolynomial ℚ) ℚ)
    rw [smul_eq_mul, mul_one] at h1
    exact h1
  · have h' := congrArg (· /ₛ gmBaseChangeTriv) h
    simp only [smul_sdiv, sdiv_self] at h'
    exact h'

/-- A point of an induced torsor along a map into a non-commutative group: `[1, 1]` in the
torsor induced from the permutations of three letters, acting on themselves, along the identity;
its underlying map is `q ↦ q⁻¹`. -/
def permInducedTriv :
    DiscTorsor.Induced (MonoidHom.id (Equiv.Perm (Fin 3))) (Equiv.Perm (Fin 3)) :=
  DiscTorsor.Induced.of 1

theorem permInducedTriv_not_left :
    ¬ ∀ (g p : Equiv.Perm (Fin 3)),
      permInducedTriv.toFun (g • p) = (MonoidHom.id (Equiv.Perm (Fin 3)) g)⁻¹ *
        permInducedTriv.toFun p := by
  intro h
  have h1 := h (Equiv.swap 0 1) (Equiv.swap 1 2)
  change ((Equiv.swap 0 1 • Equiv.swap 1 2) /ₛ (1 : Equiv.Perm (Fin 3)))⁻¹ =
    (Equiv.swap 0 1)⁻¹ * (Equiv.swap 1 2 /ₛ (1 : Equiv.Perm (Fin 3)))⁻¹ at h1
  rw [sdiv_eq_div, sdiv_eq_div, smul_eq_mul] at h1
  exact absurd h1 (by decide)

/-- The torsor induced from the permutations of three letters along the identity has six points,
not the `6 ^ 6` maps of the underlying set. -/
theorem natCard_induced_perm :
    Nat.card (DiscTorsor.Induced (MonoidHom.id (Equiv.Perm (Fin 3))) (Equiv.Perm (Fin 3))) = 6 := by
  rw [← Nat.card_eq_of_bijective _ (induced_bijective_smul_of
    (f := MonoidHom.id (Equiv.Perm (Fin 3))) (1 : Equiv.Perm (Fin 3))), Nat.card_eq_fintype_card,
    Fintype.card_perm, Fintype.card_fin]
  rfl

end Inhabitants

section Dictionary

variable {k : Type u} [CommRing k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {R : Type u} [CommRing R] [Algebra k R] {R' : Type u} [CommRing R'] [Algebra k R']

/-- Base change, equivariance: `p ↦ [1, p]` from the trivialisations of `E` to those of `E_{R'}`
is equivariant along `ArcGroup.map φ : G(O_R) → G(O_{R'})`.
Catalogue: rt-def-relative-position-two-torsors. -/
theorem baseChange_of_smul (φ : R →ₐ[k] R') (E : DiscTorsor.{u} k H R) (g : ArcGroup k H R)
    (p : E.Triv) :
    (DiscTorsor.Induced.of (g • p) : (E.baseChange φ).Triv) =
      ArcGroup.map k H φ g • (DiscTorsor.Induced.of p : (E.baseChange φ).Triv) :=
  induced_of_smul g p

/-- Base change, restriction: the restriction of `E_{R'}` sends `[1, p]` to `[1, p|_{D*}]`.
Catalogue: rt-def-relative-position-two-torsors. -/
theorem baseChange_restrict_of (φ : R →ₐ[k] R') (E : DiscTorsor.{u} k H R) (p : E.Triv) :
    (E.baseChange φ).restrict (DiscTorsor.Induced.of p) =
      (DiscTorsor.Induced.of (E.restrict p) : (E.baseChange φ).GenTriv) :=
  induced_map_of (ArcGroup.toLoopGroup k H R) _ _ E.restrict_smul (toLoopGroup_arcGroupMap φ) p

/-- Base change, independence of choices: every trivialisation of `E_{R'}` is `g • [1, p]` for
some `g ∈ G(O_{R'})`, and its restriction is `g • [1, p|_{D*}]`, whatever point `Induced.map`
chooses.
Catalogue: rt-def-relative-position-two-torsors. -/
theorem baseChange_restrict_smul_of (φ : R →ₐ[k] R') (E : DiscTorsor.{u} k H R)
    (g : ArcGroup k H R') (p : E.Triv) :
    (E.baseChange φ).restrict (g • DiscTorsor.Induced.of p) =
      ArcGroup.toLoopGroup k H R' g •
        (DiscTorsor.Induced.of (E.restrict p) : (E.baseChange φ).GenTriv) :=
  ((E.baseChange φ).restrict_smul g (DiscTorsor.Induced.of p)).trans
    (congrArg (ArcGroup.toLoopGroup k H R' g • ·) (baseChange_restrict_of φ E p))

/-- Base change commutes with `G(O) ⊆ G(F)`, as maps `G(O_R) → G(F_{R'})`.
Catalogue: rt-def-relative-position-two-torsors. -/
theorem toLoopGroup_comp_arcGroupMap (φ : R →ₐ[k] R') :
    (ArcGroup.toLoopGroup k H R').comp (ArcGroup.map k H φ) =
      (LoopGroup.map k H φ).comp (ArcGroup.toLoopGroup k H R) :=
  MonoidHom.ext (toLoopGroup_arcGroupMap φ)

/-- Base change of `β`: `β_{R'} [1, p] = [1, β p]` for every generic trivialisation `p` of `E₂`.
Catalogue: rt-def-relative-position-two-torsors. -/
theorem baseChangeHom_of (φ : R →ₐ[k] R') {E₁ E₂ : DiscTorsor.{u} k H R}
    (β : E₂.GenTriv →[LoopGroup k H R] E₁.GenTriv) (p : E₂.GenTriv) :
    DiscTorsor.baseChangeHom φ β (DiscTorsor.Induced.of p : (E₂.baseChange φ).GenTriv) =
      (DiscTorsor.Induced.of (β p) : (E₁.baseChange φ).GenTriv) := by
  change DiscTorsor.Induced.map (MonoidHom.id _) β _ = _
  exact induced_map_of (MonoidHom.id (LoopGroup k H R)) (MonoidHom.id (LoopGroup k H R')) β
    (fun g q => map_smul β g q) (fun _ => rfl) p

/-- Dictionary for the reversed arrow under base change: the automorphism `c ∈ G(F_R)` of
`E⁰|_{D*}`, recorded as `φ ↦ φ · c`, base-changes to `[1, x] ↦ [1, x · c]`.
Catalogue: rt-def-relative-position-two-torsors. -/
theorem baseChangeHom_rightMul_of (φ : R →ₐ[k] R') (c x : LoopGroup k H R) :
    DiscTorsor.baseChangeHom (E₁ := trivialTorsor k H R) (E₂ := trivialTorsor k H R) φ
        (rightMul k H R c)
        (DiscTorsor.Induced.of x : ((trivialTorsor k H R).baseChange φ).GenTriv) =
      (DiscTorsor.Induced.of (x * c) : ((trivialTorsor k H R).baseChange φ).GenTriv) := by
  exact baseChangeHom_of (E₁ := trivialTorsor k H R) (E₂ := trivialTorsor k H R) φ
    (rightMul k H R c) x

/-- Inverse: if `φ₂ ∘ β = g ∘ φ₁` and `β'` inverts `β`, then `Inv(β)` is the class of `g` and
`Inv(β')` is the class of `g⁻¹`.
Catalogue: rt-def-relative-position-two-torsors. -/
theorem relativePosition_inv {E₁ E₂ : DiscTorsor.{u} k H R}
    (β : E₂.GenTriv →[LoopGroup k H R] E₁.GenTriv) (β' : E₁.GenTriv →[LoopGroup k H R] E₂.GenTriv)
    (hβ : ∀ x, β' (β x) = x) (φ₁ : E₁.Triv) (φ₂ : E₂.Triv) (g : LoopGroup k H R)
    (hg : g • E₁.restrict φ₁ = β (E₂.restrict φ₂)) :
    DiscTorsor.relativePosition β = DoubleCoset.mk _ _ g ∧
      DiscTorsor.relativePosition β' = DoubleCoset.mk _ _ g⁻¹ := by
  refine ⟨relativePosition_eq_mk β φ₁ φ₂ g hg, relativePosition_eq_mk β' φ₂ φ₁ g⁻¹ ?_⟩
  rw [← hβ (E₂.restrict φ₂), ← hg, map_smul, inv_smul_smul]

/-- Characterisation (Remark 2.1.3): if `φ₂ ∘ β = g ∘ φ₁` over a field `K`, then
`relativePositionAlgClosure β` is the double coset of the image of `g` in `G(K̄((t)))`.
Catalogue: rt-def-relative-position-two-torsors. -/
theorem relativePositionAlgClosure_eq_mk {K : Type u} [Field K] [Algebra k K]
    {E₁ E₂ : DiscTorsor.{u} k H K} (β : E₂.GenTriv →[LoopGroup k H K] E₁.GenTriv)
    (φ₁ : E₁.Triv) (φ₂ : E₂.Triv) (g : LoopGroup k H K)
    (hg : g • E₁.restrict φ₁ = β (E₂.restrict φ₂)) :
    DiscTorsor.relativePositionAlgClosure β = DoubleCoset.mk _ _
      (LoopGroup.map k H (IsScalarTower.toAlgHom k K (AlgebraicClosure K)) g) :=
  relativePosition_baseChangeHom_eq_mk _ β φ₁ φ₂ g hg

/-- Test (Remark 2.1.3): over a field `K`, the automorphism `c` of `E⁰|_{D*_K}` has
`relativePositionAlgClosure` the class of the image of `c`. That this differs from the inverse's
class is proved only for `relativePosition`, on `𝔾_m` at `c = t`.
Catalogue: rt-def-relative-position-two-torsors. -/
theorem relativePositionAlgClosure_rightMul {K : Type u} [Field K] [Algebra k K]
    (c : LoopGroup k H K) :
    DiscTorsor.relativePositionAlgClosure (E₁ := trivialTorsor k H K) (E₂ := trivialTorsor k H K)
      (rightMul k H K c) =
      DoubleCoset.mk _ _ (LoopGroup.map k H (IsScalarTower.toAlgHom k K (AlgebraicClosure K)) c) :=
  relativePositionAlgClosure_eq_mk _ (1 : ArcGroup k H K) (1 : ArcGroup k H K) c (by
    show c * ArcGroup.toLoopGroup k H K 1 = ArcGroup.toLoopGroup k H K 1 * c
    rw [map_one, mul_one, one_mul])

end Dictionary

/-- On `𝔾_m`, the unit point takes the value `1` at `T`. -/
theorem gm_one_apply (k : Type u) [CommRing k] {A : Type u} [CommRing A] [Algebra k A] :
    ((1 : Points k (LaurentPolynomial k) A) : WithConv (LaurentPolynomial k →ₐ[k] A))
        (LaurentPolynomial.T 1) = 1 := by
  rw [Units.val_one, AlgHom.convOne_apply, LaurentPolynomial.T, AddMonoidAlgebra.counit_single]
  exact map_one (algebraMap k A)

section Sign

/-- Dictionary for the sign: on `𝔾_m` over a nontrivial ring `k`, the automorphism `t` of
`E⁰|_{D*}`, recorded as its pullback `φ ↦ φ · t`, has relative position the class of `t`, and that
class is not the class of `t⁻¹` (there is no `a, b ∈ G(O)` with `t⁻¹ = a t b`).
Catalogue: rt-def-relative-position-two-torsors. -/
theorem relativePosition_rightMul_tPow_ne_inv (k : Type u) [CommRing k] [Nontrivial k] :
    DiscTorsor.relativePosition (E₁ := trivialTorsor k (LaurentPolynomial k) k)
        (E₂ := trivialTorsor k (LaurentPolynomial k) k)
        (rightMul k _ k (tPow k (LaurentPolynomial k) (BialgHom.id k _))) =
      DoubleCoset.mk _ _ (tPow k (LaurentPolynomial k) (BialgHom.id k _)) ∧
    DiscTorsor.relativePosition (E₁ := trivialTorsor k (LaurentPolynomial k) k)
        (E₂ := trivialTorsor k (LaurentPolynomial k) k)
        (rightMul k _ k (tPow k (LaurentPolynomial k) (BialgHom.id k _))) ≠
      DoubleCoset.mk _ _ (tPow k (LaurentPolynomial k) (BialgHom.id k _))⁻¹ := by
  rw [relativePosition_rightMul]
  refine ⟨rfl, fun h => ?_⟩
  obtain ⟨x, hx, y, hy, hxy⟩ := (DoubleCoset.eq _ _ _ _).1 h
  obtain ⟨a, rfl⟩ := MonoidHom.mem_range.1 hx
  obtain ⟨b, rfl⟩ := MonoidHom.mem_range.1 hy
  have h1 : tPow k (LaurentPolynomial k) (BialgHom.id k _) *
      (ArcGroup.toLoopGroup k _ k a * tPow k (LaurentPolynomial k) (BialgHom.id k _) *
        ArcGroup.toLoopGroup k _ k b) = 1 := by
    rw [← hxy, mul_inv_cancel]
  have hT := congrArg (fun u : LoopGroup k (LaurentPolynomial k) k =>
    (u : WithConv (LaurentPolynomial k →ₐ[k] LaurentSeries k)) (LaurentPolynomial.T 1)) h1
  simp only [gm_mul_apply, AffineGrassmannianSchubertSanity.gm_one_apply] at hT
  rw [tPow_gm_apply] at hT
  change HahnSeries.single 1 1 * (HahnSeries.ofPowerSeries ℤ k
      ((a : WithConv (LaurentPolynomial k →ₐ[k] PowerSeries k)).ofConv (LaurentPolynomial.T 1)) *
      HahnSeries.single 1 1 * HahnSeries.ofPowerSeries ℤ k
      ((b : WithConv (LaurentPolynomial k →ₐ[k] PowerSeries k)).ofConv (LaurentPolynomial.T 1))) =
    1 at hT
  have h2 : HahnSeries.single (2 : ℤ) (1 : k) * HahnSeries.ofPowerSeries ℤ k
      ((a : WithConv (LaurentPolynomial k →ₐ[k] PowerSeries k)).ofConv (LaurentPolynomial.T 1) *
        (b : WithConv (LaurentPolynomial k →ₐ[k] PowerSeries k)).ofConv (LaurentPolynomial.T 1)) =
      1 := by
    rw [← hT, map_mul, show HahnSeries.single (2 : ℤ) (1 : k) =
      HahnSeries.single 1 1 * HahnSeries.single 1 1 by
        rw [HahnSeries.single_mul_single, mul_one]; rfl]
    ring
  have h0 := congrArg (fun x : LaurentSeries k => x.coeff 0) h2
  rw [show (0 : ℤ) = -2 + 2 from rfl, HahnSeries.coeff_single_mul_add, PowerSeries.coeff_coe,
    if_pos (by decide), HahnSeries.coeff_one, if_pos (by decide)] at h0
  exact one_ne_zero (h0.symm.trans (mul_zero _))

/-- The sign inside the printed regime: over the algebraically closed `K = AlgebraicClosure ℚ`,
at `gmTrivialDiscTorsor`, the modification by `t` has relative position the class of `t`, not
of `t⁻¹`.
Catalogue: rt-def-relative-position-two-torsors. -/
theorem gmTrivialDiscTorsor_relativePosition_tPow_ne_inv :
    DiscTorsor.relativePosition (E₁ := gmTrivialDiscTorsor) (E₂ := gmTrivialDiscTorsor)
        (rightMul K _ K (tPow K (LaurentPolynomial K) (BialgHom.id K _))) =
      DoubleCoset.mk _ _ (tPow K (LaurentPolynomial K) (BialgHom.id K _)) ∧
    DiscTorsor.relativePosition (E₁ := gmTrivialDiscTorsor) (E₂ := gmTrivialDiscTorsor)
        (rightMul K _ K (tPow K (LaurentPolynomial K) (BialgHom.id K _))) ≠
      DoubleCoset.mk _ _ (tPow K (LaurentPolynomial K) (BialgHom.id K _))⁻¹ :=
  relativePosition_rightMul_tPow_ne_inv K

/-- The sign at the edge of the printed regime, where the value is still defined: over the ring
`ℤ/4`, not a field, the modification of `E⁰` by `t` has relative position the class of `t`, not
of `t⁻¹`.
Catalogue: rt-def-relative-position-two-torsors. -/
theorem relativePosition_rightMul_tPow_ne_inv_zmod4 :
    DiscTorsor.relativePosition (E₁ := trivialTorsor (ZMod 4) (LaurentPolynomial (ZMod 4)) (ZMod 4))
        (E₂ := trivialTorsor (ZMod 4) (LaurentPolynomial (ZMod 4)) (ZMod 4))
        (rightMul (ZMod 4) _ (ZMod 4)
          (tPow (ZMod 4) (LaurentPolynomial (ZMod 4)) (BialgHom.id (ZMod 4) _))) ≠
      DoubleCoset.mk _ _
        (tPow (ZMod 4) (LaurentPolynomial (ZMod 4)) (BialgHom.id (ZMod 4) _))⁻¹ := by
  have : Fact (1 < 4) := ⟨by decide⟩
  exact (relativePosition_rightMul_tPow_ne_inv (ZMod 4)).2

end Sign

section DiscGroupSchemeHelpers

open CategoryTheory
open scoped TensorProduct Coalgebra

/-- The group scheme `G_D = Spec (R[[t]] ⊗_k H)` over the disc `D = Spec R[[t]]`, the base change
of `G = Spec H` along `k → R[[t]]`, as an object of `Over (Spec R[[t]])`; `k`, `H`, `R` in one
universe. -/
abbrev discGroupScheme (k : Type u) [CommRing k] (H : Type u) [CommRing H] [HopfAlgebra k H]
    (R : Type u) [CommRing R] [Algebra k R] : Over (Spec (.of (PowerSeries R))) :=
  (Spec (.of (PowerSeries R ⊗[k] H))).asOver (Spec (.of (PowerSeries R)))

/-- `A`-algebra maps `A ⊗_k H → A` are `k`-algebra maps `H → A` (Mathlib's `AlgHom.liftEquiv`),
and the bijection respects the convolution products. -/
def baseChangeConvEquiv (k : Type u) [CommRing k] (H : Type u) [CommRing H] [HopfAlgebra k H]
    (A : Type u) [CommRing A] [Algebra k A] :
    WithConv (A ⊗[k] H →ₐ[A] A) ≃* WithConv (H →ₐ[k] A) :=
  { toFun := fun f => toConv ((AlgHom.liftEquiv k A H A).symm f.ofConv)
    invFun := fun g => toConv (AlgHom.liftEquiv k A H A g.ofConv)
    left_inv := fun f => by simp
    right_inv := fun g => by simp
    map_mul' := fun f g => by
      apply WithConv.ofConv_injective
      ext x
      simp only [AlgHom.liftEquiv_symm_apply]
      rw [AlgHom.convMul_apply, AlgHom.convMul_apply, TensorProduct.comul_tmul,
        Bialgebra.comul_one, ← (ℛ k x).eq]
      simp [TensorProduct.tmul_sum, map_sum, Algebra.TensorProduct.one_def] }

end DiscGroupSchemeHelpers

section DiscGroupSchemeChecks

open CategoryTheory
open scoped TensorProduct MonObj

/-- Mathlib's bridge from a Hopf algebra to a group object over the disc: for `k`, `H`, `R` in one
universe, `Spec (R[[t]] ⊗_k H)` over `Spec R[[t]]` carries a `GrpObj` structure, found by instance
search (base change of the Hopf algebra, then `hopfSpec` through `asOver`).
Catalogue: rt-def-relative-position-two-torsors. -/
theorem discGroupScheme_grpObj (k : Type u) [CommRing k] (H : Type u) [CommRing H]
    [HopfAlgebra k H] (R : Type u) [CommRing R] [Algebra k R] :
    Nonempty (GrpObj ((Spec (.of (PowerSeries R ⊗[k] H))).asOver (Spec (.of (PowerSeries R))))) :=
  ⟨inferInstance⟩

/-- The sections of `G_D` over the disc are the arc group: the group of morphisms from the
terminal object `Over.mk (𝟙 D)` to `discGroupScheme k H R` in `Over D` (the product from the group
object) is isomorphic, as a group, to `G(O) = ArcGroup k H R`.
Catalogue: rt-def-relative-position-two-torsors. -/
theorem discGroupScheme_sections (k : Type u) [CommRing k] (H : Type u) [CommRing H]
    [HopfAlgebra k H] (R : Type u) [CommRing R] [Algebra k R] :
    Nonempty ((Over.mk (𝟙 (Spec (.of (PowerSeries R)))) ⟶ discGroupScheme k H R) ≃*
      ArcGroup k H R) := by
  let e : Over.mk (𝟙 (Spec (.of (PowerSeries R)))) ≅
      (Spec (.of (PowerSeries R))).asOver (Spec (.of (PowerSeries R))) :=
    Over.isoMk (Iso.refl _) (by
      simp [specOverSpec_over, Algebra.algebraMap_self]
      exact Category.comp_id _)
  let c : ((Spec (.of (PowerSeries R))).asOver (Spec (.of (PowerSeries R))) ⟶
      discGroupScheme k H R) ≃* (Over.mk (𝟙 (Spec (.of (PowerSeries R)))) ⟶
      discGroupScheme k H R) :=
    { toFun := fun f => e.hom ≫ f
      invFun := fun f => e.inv ≫ f
      left_inv := fun f => by simp
      right_inv := fun f => by simp
      map_mul' := fun f g => by
        rw [Hom.mul_def, Hom.mul_def, ← Category.assoc, CartesianMonoidalCategory.comp_lift] }
  exact ⟨(toUnits (G := Over.mk (𝟙 (Spec (.of (PowerSeries R)))) ⟶
    discGroupScheme k H R)).trans (Units.mapEquiv (c.symm.trans
      ((Spec.mapMulEquiv (R := PowerSeries R)).symm.trans
        (baseChangeConvEquiv k H (PowerSeries R)))))⟩

end DiscGroupSchemeChecks

section CoefficientMap

variable {k R R' R'' : Type*} [CommRing k] [CommRing R] [CommRing R'] [CommRing R'']
  [Algebra k R] [Algebra k R'] [Algebra k R'']

/-- On elements the coefficient map is Mathlib's `HahnSeries.map` at `f`: the coefficient of `tⁿ`
in the image is `f` of the coefficient of `tⁿ`.
Catalogue: rt-def-relative-position-two-torsors. -/
theorem mapAlgHom_coeff (f : R →ₐ[k] R') (x : LaurentSeries R) (n : ℤ) :
    (LaurentSeries.mapAlgHom f x).coeff n = f (x.coeff n) :=
  congrArg (fun y : LaurentSeries R' => y.coeff n)
    (show LaurentSeries.mapAlgHom f x = x.map (f : R →+* R') from rfl)

/-- The coefficient map fixes the uniformizer and every power of it, poles included: `r tⁿ` goes
to `f(r) tⁿ` for every integer `n`.
Catalogue: rt-def-relative-position-two-torsors. -/
theorem mapAlgHom_single (f : R →ₐ[k] R') (n : ℤ) (r : R) :
    LaurentSeries.mapAlgHom f (HahnSeries.single n r) = HahnSeries.single n (f r) :=
  HahnSeries.map_single (f : R →+* R').toAddMonoidHom.toZeroHom

/-- The coefficient map sends `t` to `t`.
Catalogue: rt-def-relative-position-two-torsors. -/
theorem mapAlgHom_uniformizer (f : R →ₐ[k] R') :
    LaurentSeries.mapAlgHom f (HahnSeries.single 1 1) = HahnSeries.single 1 1 := by
  rw [mapAlgHom_single, map_one]

/-- On the constants `R ⊆ R((t))` the coefficient map is `f`.
Catalogue: rt-def-relative-position-two-torsors. -/
theorem mapAlgHom_C (f : R →ₐ[k] R') (r : R) :
    LaurentSeries.mapAlgHom f (HahnSeries.C r) = HahnSeries.C (f r) :=
  mapAlgHom_single f 0 r

/-- The coefficient map of the identity is the identity.
Catalogue: rt-def-relative-position-two-torsors. -/
theorem mapAlgHom_id :
    LaurentSeries.mapAlgHom (AlgHom.id k R) = AlgHom.id k (LaurentSeries R) :=
  AlgHom.ext fun _ => HahnSeries.ext rfl

/-- Base change in two steps `R → R' → R''` is base change along the composite.
Catalogue: rt-def-relative-position-two-torsors. -/
theorem mapAlgHom_comp (g : R' →ₐ[k] R'') (f : R →ₐ[k] R') :
    LaurentSeries.mapAlgHom (g.comp f) =
      (LaurentSeries.mapAlgHom g).comp (LaurentSeries.mapAlgHom f) :=
  AlgHom.ext fun _ => HahnSeries.ext rfl

/-- Restriction from the disc to the punctured disc commutes with base change: on
`R[[t]] ⊆ R((t))` the coefficient map is Mathlib's `PowerSeries.map`.
Catalogue: rt-def-relative-position-two-torsors. -/
theorem mapAlgHom_ofPowerSeries (f : R →ₐ[k] R') (p : PowerSeries R) :
    LaurentSeries.mapAlgHom f (HahnSeries.ofPowerSeries ℤ R p) =
      HahnSeries.ofPowerSeries ℤ R' (PowerSeries.map (f : R →+* R') p) := by
  refine HahnSeries.ext (funext fun n => ?_)
  change f ((HahnSeries.ofPowerSeries ℤ R p).coeff n) = _
  rw [PowerSeries.coeff_coe, PowerSeries.coeff_coe]
  split_ifs
  · exact map_zero f
  · exact (PowerSeries.coeff_map (f : R →+* R') _ p).symm

/-- Along an injective map of coefficient rings (a field `K` into a larger field, say) base
change of Laurent series is injective.
Catalogue: rt-def-relative-position-two-torsors. -/
theorem mapAlgHom_injective (f : R →ₐ[k] R') (hf : Function.Injective f) :
    Function.Injective (LaurentSeries.mapAlgHom f) := fun _ _ h =>
  HahnSeries.ext (funext fun n => hf (congrArg (fun z => HahnSeries.coeff z n) h))

/-- Along an injective `f` the coefficient map keeps the support, hence the order of pole or
zero, of every Laurent series.
Catalogue: rt-def-relative-position-two-torsors. -/
theorem mapAlgHom_support (f : R →ₐ[k] R') (hf : Function.Injective f) (x : LaurentSeries R) :
    (LaurentSeries.mapAlgHom f x).support = x.support := by
  ext n
  rw [HahnSeries.mem_support, HahnSeries.mem_support, mapAlgHom_coeff, Ne, Ne,
    map_eq_zero_iff f hf]

/-- Along a surjective `f` (a quotient `R → R/𝔭`, say) the coefficient map is surjective: every
Laurent series over `R'` lifts coefficient by coefficient.
Catalogue: rt-def-relative-position-two-torsors. -/
theorem mapAlgHom_surjective (f : R →ₐ[k] R') (hf : Function.Surjective f) :
    Function.Surjective (LaurentSeries.mapAlgHom f) := by
  classical
  intro y
  refine ⟨y.map (⟨fun r => if r = 0 then 0 else Function.surjInv hf r, if_pos rfl⟩ :
    ZeroHom R' R), HahnSeries.ext (funext fun n => ?_)⟩
  rw [mapAlgHom_coeff]
  change f (if y.coeff n = 0 then 0 else Function.surjInv hf (y.coeff n)) = y.coeff n
  split_ifs with h
  · rw [map_zero, h]
  · exact Function.surjInv_eq hf _

/-- The source's case `K → K̄`: base change of Laurent series from a field `K` over `k` to its
algebraic closure is injective.
Catalogue: rt-def-relative-position-two-torsors. -/
theorem mapAlgHom_algebraicClosure_injective {K : Type*} [Field K] [Algebra k K] :
    Function.Injective
      (LaurentSeries.mapAlgHom (IsScalarTower.toAlgHom k K (AlgebraicClosure K))) :=
  mapAlgHom_injective _ (algebraMap K (AlgebraicClosure K)).injective

end CoefficientMap

section CoefficientMapValues

/-- Reduction mod 2 of Laurent series over `ℤ` sends `t` to `t`.
Catalogue: rt-def-relative-position-two-torsors. -/
theorem mapAlgHom_int_zmod_two_t :
    LaurentSeries.mapAlgHom (Algebra.ofId ℤ (ZMod 2)) (HahnSeries.single 1 1) =
      HahnSeries.single 1 1 :=
  mapAlgHom_uniformizer _

/-- Base change from `ℚ` to `ℝ` sends `t` to `t`, not to `-t`.
Catalogue: rt-def-relative-position-two-torsors. -/
theorem mapAlgHom_rat_real_t :
    LaurentSeries.mapAlgHom (Algebra.ofId ℚ ℝ) (HahnSeries.single 1 1) =
      HahnSeries.single 1 1 :=
  mapAlgHom_uniformizer _

/-- Base change from `ℚ` to `ℝ` sends the pole `t⁻¹` to `t⁻¹`.
Catalogue: rt-def-relative-position-two-torsors. -/
theorem mapAlgHom_rat_real_t_inv :
    LaurentSeries.mapAlgHom (Algebra.ofId ℚ ℝ) (HahnSeries.single (-1) 1) =
      HahnSeries.single (-1) 1 := by
  rw [mapAlgHom_single, map_one]

/-- Reduction mod 2 sends `2 + t` to `t`: the coefficients are reduced, the exponents kept.
Catalogue: rt-def-relative-position-two-torsors. -/
theorem mapAlgHom_int_zmod_two_two_add_t :
    LaurentSeries.mapAlgHom (Algebra.ofId ℤ (ZMod 2))
        (HahnSeries.single 0 2 + HahnSeries.single 1 1) = HahnSeries.single 1 1 := by
  rw [map_add, mapAlgHom_single, mapAlgHom_single, map_one]
  have h : (Algebra.ofId ℤ (ZMod 2)) 2 = 0 := by decide
  rw [h, HahnSeries.single_eq_zero, zero_add]

/-- Reduction mod 2 of Laurent series is not injective: it kills `2 ≠ 0`.
Catalogue: rt-def-relative-position-two-torsors. -/
theorem mapAlgHom_int_zmod_two_not_injective :
    ¬ Function.Injective (LaurentSeries.mapAlgHom (Algebra.ofId ℤ (ZMod 2))) := by
  intro h
  have h2 : LaurentSeries.mapAlgHom (Algebra.ofId ℤ (ZMod 2)) (HahnSeries.single 0 2) =
      LaurentSeries.mapAlgHom (Algebra.ofId ℤ (ZMod 2)) 0 := by
    rw [mapAlgHom_single, map_zero]
    have h0 : (Algebra.ofId ℤ (ZMod 2)) 2 = 0 := by decide
    rw [h0, HahnSeries.single_eq_zero]
  have := congrArg (fun z : LaurentSeries ℤ => z.coeff 0) (h h2)
  simp at this

/-- The coefficient Frobenius of a finite field `k` on `R((t))` fixes `t`; the `#k`-power
Frobenius of the ring `R((t))` sends `t` to `t^{#k}`: the two differ for every nontrivial `R`.
Catalogue: rt-def-relative-position-two-torsors. -/
theorem mapAlgHom_frobenius_ne_pow (k : Type*) [Field k] [Fintype k] (R : Type*) [CommRing R]
    [Algebra k R] [Nontrivial R] :
    LaurentSeries.mapAlgHom (FiniteField.frobeniusAlgHom k R) (HahnSeries.single 1 1) ≠
      (HahnSeries.single 1 1 : LaurentSeries R) ^ Fintype.card k := by
  rw [mapAlgHom_uniformizer, HahnSeries.single_pow]
  intro h
  have h1 := congrArg (fun z : LaurentSeries R => z.coeff 1) h
  have hk : (Fintype.card k • (1 : ℤ)) ≠ 1 := by
    have := Fintype.one_lt_card (α := k)
    simp only [nsmul_eq_mul, mul_one]
    omega
  simp only [HahnSeries.coeff_single_same, HahnSeries.coeff_single_of_ne hk.symm] at h1
  exact one_ne_zero h1

/-- Over `𝔽₂`: the coefficient Frobenius fixes `t`, the Frobenius of `𝔽₂((t))` sends `t` to `t²`.
Catalogue: rt-def-relative-position-two-torsors. -/
theorem mapAlgHom_frobenius_ne_frobenius :
    LaurentSeries.mapAlgHom (FiniteField.frobeniusAlgHom (ZMod 2) (ZMod 2))
        (HahnSeries.single 1 1) ≠
      (HahnSeries.single 1 1 : LaurentSeries (ZMod 2)) ^ 2 := by
  rw [mapAlgHom_uniformizer, HahnSeries.single_pow]
  intro h
  have := congrArg (fun z : LaurentSeries (ZMod 2) => z.coeff 1) h
  simp at this

end CoefficientMapValues

end AffineGrassmannianSchubertSanity

