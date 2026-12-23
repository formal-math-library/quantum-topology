import Canon.AlgebraicGeometry.RanSpace.Action
import Canon.RepresentationTheory.GeometricLanglands.Oper.QuantumCenter
import Mathlib.Algebra.Category.Ring.Basic
import Mathlib.RingTheory.AdicCompletion.Algebra
import Mathlib.RingTheory.Derivation.DifferentialRing
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.PowerSeries.Derivative

universe u

open CategoryTheory PowerSeries TensorProduct
open scoped LaurentSeries

namespace AlgebraicGeometry

variable {k A : Type u} [CommRing k] [CommRing A] [Algebra k A] (c : CurveCoordinate k A)

/-- A commutative `D_X`-algebra, `X = Spec A` with étale coordinate `c`: a ring `B` under `A` with
a derivation `∇ = ∇_∂` lifting `∂` (a flat connection); `Spec B` is an affine D-scheme over `X`.
See more: Arinkin et al., Proof of the geometric Langlands conjecture IV, §5.5.1, p. 41, unnumbered.
Catalogue: rt-con-local-spaces-horizontal-jets-horizontal-loops-d-scheme. -/
structure DAlgCat where
  /-- The ring of functions `B`. -/
  ring : CommRingCat.{u}
  /-- The structure map `A → B`. -/
  structureMap : A →+* ring
  /-- The connection `∇`, a derivation: additive, with the Leibniz rule `deriv_mul`. -/
  deriv : ring →+ ring
  deriv_mul (a b : ring) : deriv (a * b) = a * deriv b + b * deriv a
  deriv_structureMap (a : A) : deriv (structureMap a) = structureMap (c.deriv a)

namespace DAlgCat
variable {c}

/-- A map of `D_X`-algebras: a ring map under `A` intertwining the connections.
See more: Arinkin et al., Proof of the geometric Langlands conjecture IV, §5.5.3, p. 41, unnumbered.
Catalogue: rt-con-relative-spaces-horizontal-jets-loops-ran-restriction-map-s-. -/
@[ext]
structure Hom (S T : DAlgCat c) where
  /-- The underlying ring map. -/
  toRingHom : S.ring →+* T.ring
  comp_structureMap : toRingHom.comp S.structureMap = T.structureMap
  map_deriv (s : S.ring) : toRingHom (S.deriv s) = T.deriv (toRingHom s)

/-- The category of `D_X`-algebras: identities and composites of ring maps.
See more: Arinkin et al., Proof of the geometric Langlands conjecture IV, §5.5.3, p. 41, unnumbered.
Catalogue: rt-con-relative-spaces-horizontal-jets-loops-ran-restriction-map-s-. -/
instance : Category.{u} (DAlgCat c) where
  Hom := Hom
  id S := ⟨RingHom.id _, RingHom.id_comp _, fun _ => rfl⟩
  comp f g := ⟨g.toRingHom.comp f.toRingHom, by
    rw [RingHom.comp_assoc, f.comp_structureMap, g.comp_structureMap], fun s => by
    rw [RingHom.comp_apply, RingHom.comp_apply, f.map_deriv, g.map_deriv]⟩
  id_comp f := Hom.ext (RingHom.comp_id _)
  comp_id f := Hom.ext (RingHom.id_comp _)
  assoc f g h := Hom.ext rfl

/-- The ring map of a composite.
See more: Arinkin et al., Proof of the geometric Langlands conjecture IV, §5.5.3, p. 41, unnumbered.
Catalogue: rt-con-relative-spaces-horizontal-jets-loops-ran-restriction-map-s-. -/
@[simp]
theorem comp_toRingHom {S T U : DAlgCat c} (f : S ⟶ T) (g : T ⟶ U) :
    (f ≫ g).toRingHom = g.toRingHom.comp f.toRingHom := rfl

/-- The ring map of an identity.
See more: Arinkin et al., Proof of the geometric Langlands conjecture IV, §5.5.3, p. 41, unnumbered.
Catalogue: rt-con-relative-spaces-horizontal-jets-loops-ran-restriction-map-s-. -/
@[simp]
theorem id_toRingHom (S : DAlgCat c) : (𝟙 S : S ⟶ S).toRingHom = RingHom.id _ := rfl

/-- `Sect_∇(Spec C, Z)`: ring maps `φ : B → C` under `A` with `φ ∘ ∇_B = ∇_C ∘ φ`.
See more: Arinkin et al., Proof of the geometric Langlands conjecture IV, §5.5.1, p. 41, unnumbered.
Catalogue: rt-con-local-spaces-horizontal-jets-horizontal-loops-d-scheme. -/
def sections (Z T : DAlgCat c) : Set (Z.ring →+* T.ring) :=
  {φ | φ.comp Z.structureMap = T.structureMap ∧ ∀ b, φ (Z.deriv b) = T.deriv (φ b)}

/-- `Sect_∇(Spec C, Z)` is the set of morphisms `Z ⟶ T` of `D_X`-algebras.
See more: Arinkin et al., Proof of the geometric Langlands conjecture IV, §5.5.1, p. 41, unnumbered.
Catalogue: rt-con-local-spaces-horizontal-jets-horizontal-loops-d-scheme. -/
def sectionsEquivHom (Z T : DAlgCat c) : Z.sections T ≃ (Z ⟶ T) where
  toFun φ := ⟨φ.1, φ.2.1, φ.2.2⟩
  invFun f := ⟨f.toRingHom, f.comp_structureMap, f.map_deriv⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Restriction of horizontal sections along `Spec T → Spec S`, composition with `S → T`.
See more: Arinkin et al., Proof of the geometric Langlands conjecture IV, §5.5.3, p. 41, unnumbered.
Catalogue: rt-con-relative-spaces-horizontal-jets-loops-ran-restriction-map-s-. -/
def Hom.mapSections {S T : DAlgCat c} (f : Hom S T) (Z : DAlgCat c) :
    Z.sections S → Z.sections T := fun φ =>
  ⟨f.toRingHom.comp φ.1, by rw [RingHom.comp_assoc, φ.2.1, f.comp_structureMap], fun b => by
    rw [RingHom.comp_apply, RingHom.comp_apply, φ.2.2 b, f.map_deriv]⟩

/-- A Leibniz additive endomorphism of `B` as a Mathlib `Derivation ℤ B B`.
See more: Arinkin et al., Proof of the geometric Langlands conjecture IV, §5.5.1, p. 41, unnumbered.
Catalogue: rt-con-local-spaces-horizontal-jets-horizontal-loops-d-scheme. -/
def intDerivation {B : Type u} [CommRing B] (D : B →+ B)
    (h : ∀ a b, D (a * b) = a * D b + b * D a) : Derivation ℤ B B :=
  Derivation.mk' D.toIntLinearMap h

variable (c) in
/-- The coordinate field `∂` as Mathlib's `Differential A`.
See more: Arinkin et al., Proof of the geometric Langlands conjecture IV, §5.5.1, p. 41, unnumbered.
Catalogue: rt-con-local-spaces-horizontal-jets-horizontal-loops-d-scheme. -/
abbrev differential : Differential A :=
  ⟨intDerivation c.deriv.toLinearMap.toAddMonoidHom fun a b => c.deriv.leibniz a b⟩

/-- The connection `∇` of a `D_X`-algebra as a Mathlib `Derivation ℤ B B`.
See more: Arinkin et al., Proof of the geometric Langlands conjecture IV, §5.5.1, p. 41, unnumbered.
Catalogue: rt-con-local-spaces-horizontal-jets-horizontal-loops-d-scheme. -/
def toDerivation (Z : DAlgCat c) : Derivation ℤ Z.ring Z.ring :=
  intDerivation Z.deriv Z.deriv_mul

variable (c) in
/-- A Mathlib `DifferentialAlgebra` over `(A, ∂)` as a `D_X`-algebra.
See more: Arinkin et al., Proof of the geometric Langlands conjecture IV, §5.5.1, p. 41, unnumbered.
Catalogue: rt-con-local-spaces-horizontal-jets-horizontal-loops-d-scheme. -/
def ofDifferentialAlgebra (B : Type u) [CommRing B] [Algebra A B] [Differential B]
    [@DifferentialAlgebra A B _ _ _ (differential c) _] : DAlgCat c where
  ring := CommRingCat.of B
  structureMap := algebraMap A B
  deriv := (Differential.deriv : Derivation ℤ B B).toLinearMap.toAddMonoidHom
  deriv_mul a b := (Differential.deriv : Derivation ℤ B B).leibniz a b
  deriv_structureMap a := @DifferentialAlgebra.deriv_algebraMap A B _ _ _ (differential c) _ _ a

variable (c) in
/-- A `DAlgebra c B` of `Oper.QuantumCenter` (a `k`-derivation of `B` extending `∂`) as a
`D_X`-algebra.
See more: Arinkin et al., Proof of the geometric Langlands conjecture IV, §5.5.1, p. 41, unnumbered.
Catalogue: rt-con-local-spaces-horizontal-jets-horizontal-loops-d-scheme. -/
def ofDAlgebra (B : Type u) [CommRing B] [Algebra k B] [Algebra A B] [IsScalarTower k A B]
    (D : DAlgebra c B) : DAlgCat c where
  ring := CommRingCat.of B
  structureMap := algebraMap A B
  deriv := D.conn.toLinearMap.toAddMonoidHom
  deriv_mul a b := D.conn.leibniz a b
  deriv_structureMap := D.conn_algebraMap

/-- A `D_X`-algebra as a `DAlgebra c` of `Oper.QuantumCenter` (`B` a `k`- and `A`-algebra through
its structure map; `∇` is `k`-linear since it kills the image of `k`).
See more: Arinkin et al., Proof of the geometric Langlands conjecture IV, §5.5.1, p. 41, unnumbered.
Catalogue: rt-con-local-spaces-horizontal-jets-horizontal-loops-d-scheme. -/
def toDAlgebra (Z : DAlgCat c) :
    letI := Z.structureMap.toAlgebra
    letI : Algebra k Z.ring := (Z.structureMap.comp (algebraMap k A)).toAlgebra
    haveI : IsScalarTower k A Z.ring := IsScalarTower.of_algebraMap_eq fun _ => rfl
    DAlgebra c Z.ring :=
  letI := Z.structureMap.toAlgebra
  letI : Algebra k Z.ring := (Z.structureMap.comp (algebraMap k A)).toAlgebra
  haveI : IsScalarTower k A Z.ring := IsScalarTower.of_algebraMap_eq fun _ => rfl
  { conn := Derivation.mk'
      { toFun := Z.deriv
        map_add' := Z.deriv.map_add
        map_smul' := fun r z => by
          change Z.deriv (Z.structureMap (algebraMap k A r) * z) =
            Z.structureMap (algebraMap k A r) * Z.deriv z
          rw [Z.deriv_mul, Z.deriv_structureMap, Derivation.map_algebraMap, map_zero, mul_zero,
            add_zero] }
      Z.deriv_mul
    conn_algebraMap := Z.deriv_structureMap }

end DAlgCat

/-- An `R`-point `x = point` of `X` with a formal coordinate `t`: the Taylor expansion
`A → R⟦t⟧` at `x`, a `k`-algebra map intertwining `∂` with `d/dt`, with constant term `x`.
See more: Arinkin et al., Proof of the geometric Langlands conjecture IV, §5.5.1, p. 41, unnumbered.
Catalogue: rt-con-local-spaces-horizontal-jets-horizontal-loops-d-scheme. -/
structure FormalCoordinate (R : Type u) [CommRing R] [Algebra k R] where
  /-- The point `x ∈ X(R)`. -/
  point : A →ₐ[k] R
  /-- The Taylor expansion at `x`, a map of `k`-algebras. -/
  taylor : A →ₐ[k] R⟦X⟧
  taylor_deriv (a : A) : taylor (c.deriv a) = d⁄dX R (taylor a)
  constantCoeff_taylor : (constantCoeff (R := R)).comp (taylor : A →+* R⟦X⟧) = point.toRingHom

end AlgebraicGeometry

/-- Coefficientwise `g` on Laurent series, a ring map `R⸨t⸩ → R'⸨t⸩`.
See more: Arinkin et al., Proof of the geometric Langlands conjecture IV, §5.5.1, p. 41, unnumbered.
Catalogue: rt-con-local-spaces-horizontal-jets-horizontal-loops-d-scheme. -/
def LaurentSeries.mapRingHom {R R' : Type u} [CommRing R] [CommRing R'] (g : R →+* R') :
    R⸨X⸩ →+* R'⸨X⸩ where
  toFun F := F.map g
  map_one' := by
    ext n
    simp only [HahnSeries.map_coeff, HahnSeries.coeff_one]
    split_ifs <;> simp only [map_one, map_zero]
  map_mul' _ _ := HahnSeries.map_mul g.toNonUnitalRingHom
  map_zero' := by ext; simp only [HahnSeries.map_coeff, HahnSeries.coeff_zero, map_zero]
  map_add' _ _ := by ext; simp only [HahnSeries.map_coeff, HahnSeries.coeff_add, map_add]

namespace AlgebraicGeometry

variable {k A : Type u} [CommRing k] [CommRing A] [Algebra k A] (c : CurveCoordinate k A)

namespace FormalCoordinate
variable {c} {R : Type u} [CommRing R] [Algebra k R] (x : FormalCoordinate c R)

/-- The formal disk `D_x = Spf R⟦t⟧` with `d/dt`.
See more: Arinkin et al., Proof of the geometric Langlands conjecture IV, §5.5.1, p. 41, unnumbered.
Catalogue: rt-con-local-spaces-horizontal-jets-horizontal-loops-d-scheme. -/
noncomputable def disk : DAlgCat c where
  ring := CommRingCat.of R⟦X⟧
  structureMap := x.taylor.toRingHom
  deriv := (d⁄dX R).toLinearMap.toAddMonoidHom
  deriv_mul a b := (d⁄dX R).leibniz a b
  deriv_structureMap a := (x.taylor_deriv a).symm

/-- The punctured formal disk `D_x − x = Spec R⸨t⸩` with `d/dt` (Mathlib's
`LaurentSeries.derivative`; Leibniz via the Euler operator `θ = t d/dt`, `d/dt = t⁻¹ θ`).
See more: Arinkin et al., Proof of the geometric Langlands conjecture IV, §5.5.1, p. 41, unnumbered.
Catalogue: rt-con-local-spaces-horizontal-jets-horizontal-loops-d-scheme. -/
noncomputable def puncturedDisk : DAlgCat c where
  ring := CommRingCat.of R⸨X⸩
  structureMap := (HahnSeries.ofPowerSeries ℤ R).comp x.taylor.toRingHom
  deriv := (LaurentSeries.derivative (V := R) R).toAddMonoidHom
  deriv_mul f g := by
    change LaurentSeries.derivative (V := R) R (f * g) = f * LaurentSeries.derivative R g +
      g * LaurentSeries.derivative R f
    let θ : R⸨X⸩ → R⸨X⸩ := fun f => ⟨fun n => n • f.coeff n, f.isPWO_support.mono fun n hn => by
      rw [HahnSeries.mem_support]; exact fun h => hn (by simp only [h, smul_zero])⟩
    have hs : ∀ f : R⸨X⸩, (θ f).support ⊆ f.support := fun f n hn => by
      rw [HahnSeries.mem_support] at hn ⊢; exact fun h => hn (by simp only [θ, h, smul_zero])
    have hθ : ∀ f g : R⸨X⸩, θ (f * g) = θ f * g + f * θ g := fun f g => by
      ext n
      rw [HahnSeries.coeff_add, HahnSeries.coeff_mul_left' f.isPWO_support (hs f),
        HahnSeries.coeff_mul_right' g.isPWO_support (hs g), ← Finset.sum_add_distrib]
      change n • (f * g).coeff n = _
      rw [HahnSeries.coeff_mul, Finset.smul_sum]
      refine Finset.sum_congr rfl fun ij hij => ?_
      change n • _ = ij.1 • f.coeff ij.1 * g.coeff ij.2 + f.coeff ij.1 * (ij.2 • g.coeff ij.2)
      rw [← (Finset.mem_antidiagonal.1 hij).2.2, add_smul, smul_mul_assoc, mul_smul_comm]
    have hd : ∀ f : R⸨X⸩, LaurentSeries.derivative R f = HahnSeries.single (-1) 1 * θ f :=
      fun f => by
        ext n
        conv_rhs => rw [show n = n + 1 + -1 by ring]
        rw [HahnSeries.coeff_single_mul_add, one_mul, LaurentSeries.derivative_apply,
          LaurentSeries.hasseDeriv_coeff,
          Nat.cast_one, Ring.choose_one_right]
    rw [hd, hd, hd, hθ]
    ring
  deriv_structureMap a := by
    rw [RingHom.comp_apply, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      x.taylor_deriv]
    generalize x.taylor a = g
    ext n
    show (LaurentSeries.derivative (V := R) R (HahnSeries.ofPowerSeries ℤ R g)).coeff n = _
    rw [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff, PowerSeries.coeff_coe,
      PowerSeries.coeff_coe, Nat.cast_one, Ring.choose_one_right]
    split_ifs with h₁ h₂ h₂
    · rw [smul_zero]
    · exact absurd h₁ (by omega)
    · rw [show n + 1 = 0 by omega, zero_smul]
    · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.1 h₂)
      rw [show ((m : ℤ) + 1).natAbs = m + 1 by omega, show (m : ℤ).natAbs = m by omega,
        coeff_derivative, zsmul_eq_mul]
      push_cast
      ring

/-- Restriction along `D_x − x → D_x`: `R⟦t⟧ → R⸨t⸩` (`HahnSeries.ofPowerSeries`).
See more: Arinkin et al., Proof of the geometric Langlands conjecture IV, §5.5.2–5.5.3, p. 41.
Catalogue: rt-con-relative-spaces-horizontal-jets-loops-ran-restriction-map-s-. -/
noncomputable def diskToPuncturedDisk : x.disk ⟶ x.puncturedDisk where
  toRingHom := HahnSeries.ofPowerSeries ℤ R
  comp_structureMap := rfl
  map_deriv := fun (g : R⟦X⟧) => Eq.symm <| HahnSeries.ext <| funext fun n => by
    change (LaurentSeries.derivative (V := R) R (HahnSeries.ofPowerSeries ℤ R g)).coeff n =
      (HahnSeries.ofPowerSeries ℤ R (d⁄dX R g)).coeff n
    rw [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff, PowerSeries.coeff_coe,
      PowerSeries.coeff_coe, Nat.cast_one, Ring.choose_one_right]
    split_ifs with h₁ h₂ h₂
    · rw [smul_zero]
    · exact absurd h₁ (by omega)
    · rw [show n + 1 = 0 by omega, zero_smul]
    · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.1 h₂)
      rw [show ((m : ℤ) + 1).natAbs = m + 1 by omega, show (m : ℤ).natAbs = m by omega,
        coeff_derivative, zsmul_eq_mul]
      push_cast
      ring

variable {R' : Type u} [CommRing R'] [Algebra k R'] (g : R →ₐ[k] R')

/-- Base change of a formal coordinate along `g : R →ₐ[k] R'`: the point `g ∘ x` with the Taylor
map `PowerSeries.mapAlgHom g ∘ taylor`.
See more: Arinkin et al., Proof of the geometric Langlands conjecture IV, §5.5.1, p. 41, unnumbered.
Catalogue: rt-con-local-spaces-horizontal-jets-horizontal-loops-d-scheme. -/
noncomputable def map : FormalCoordinate c R' where
  point := g.comp x.point
  taylor := (PowerSeries.mapAlgHom g).comp x.taylor
  taylor_deriv a := by
    rw [AlgHom.comp_apply, AlgHom.comp_apply, x.taylor_deriv]
    ext n
    simp only [mapAlgHom_apply, coeff_derivative, coeff_map, map_mul, map_add, map_natCast, map_one]
  constantCoeff_taylor := by
    ext a
    have h := RingHom.congr_fun x.constantCoeff_taylor a
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      AlgHom.coe_comp, Function.comp_apply, mapAlgHom_apply] at h ⊢
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, h]
    rfl

/-- Base change `D_x → D_{g x}` of formal disks: `PowerSeries.map g`.
See more: Arinkin et al., Proof of the geometric Langlands conjecture IV, §5.5.1, p. 41, unnumbered.
Catalogue: rt-con-local-spaces-horizontal-jets-horizontal-loops-d-scheme. -/
noncomputable def diskMap : x.disk ⟶ (x.map g).disk where
  toRingHom := PowerSeries.map g.toRingHom
  comp_structureMap := rfl
  map_deriv := fun (s : R⟦X⟧) => PowerSeries.ext fun n => by
    change coeff n (PowerSeries.map g.toRingHom (d⁄dX R s)) =
      coeff n (d⁄dX R' (PowerSeries.map g.toRingHom s))
    rw [coeff_map, coeff_derivative, coeff_derivative, coeff_map, map_mul, map_add, map_natCast,
      map_one]

/-- Base change `D_x − x → D_{g x} − g x` of punctured formal disks: `g` on Laurent
coefficients.
See more: Arinkin et al., Proof of the geometric Langlands conjecture IV, §5.5.1, p. 41, unnumbered.
Catalogue: rt-con-local-spaces-horizontal-jets-horizontal-loops-d-scheme. -/
noncomputable def puncturedDiskMap : x.puncturedDisk ⟶ (x.map g).puncturedDisk where
  toRingHom := LaurentSeries.mapRingHom g.toRingHom
  comp_structureMap := RingHom.ext fun a => HahnSeries.ext <| funext fun n => by
    change g ((HahnSeries.ofPowerSeries ℤ R (x.taylor a)).coeff n) =
      (HahnSeries.ofPowerSeries ℤ R' (PowerSeries.map g.toRingHom (x.taylor a))).coeff n
    rw [PowerSeries.coeff_coe, PowerSeries.coeff_coe]
    split_ifs
    · exact map_zero g
    · rw [coeff_map]
      rfl
  map_deriv := fun (s : R⸨X⸩) => HahnSeries.ext <| funext fun n => by
    change g ((LaurentSeries.hasseDeriv R 1 s).coeff n) =
      (LaurentSeries.hasseDeriv R' 1 (s.map g)).coeff n
    rw [LaurentSeries.hasseDeriv_coeff, LaurentSeries.hasseDeriv_coeff, map_zsmul,
      HahnSeries.map_coeff]

end FormalCoordinate

namespace DAlgCat
variable {c} (Z : DAlgCat c) {R : Type u} [CommRing R] [Algebra k R] (x : FormalCoordinate c R)

/-- `L^+_∇(Z)_x = Sect_∇(D_x, Z)`, the horizontal jets of `Z` at `x` (`R`-points).
See more: Arinkin et al., Proof of the geometric Langlands conjecture IV, §5.5.1, p. 41, unnumbered.
Catalogue: rt-con-local-spaces-horizontal-jets-horizontal-loops-d-scheme. -/
def horizontalJets : Set (Z.ring →+* R⟦X⟧) := Z.sections x.disk

/-- `L_∇(Z)_x = Sect_∇(D_x − x, Z)`, the horizontal loops of `Z` at `x` (`R`-points).
See more: Arinkin et al., Proof of the geometric Langlands conjecture IV, §5.5.1, p. 41, unnumbered.
Catalogue: rt-con-local-spaces-horizontal-jets-horizontal-loops-d-scheme. -/
def horizontalLoops : Set (Z.ring →+* R⸨X⸩) := Z.sections x.puncturedDisk

variable {R' : Type u} [CommRing R'] [Algebra k R'] (g : R →ₐ[k] R')

/-- Base change `L^+_∇(Z)_x(R) → L^+_∇(Z)_{g x}(R')` along `g : R →ₐ[k] R'`.
See more: Arinkin et al., Proof of the geometric Langlands conjecture IV, §5.5.1, p. 41, unnumbered.
Catalogue: rt-con-local-spaces-horizontal-jets-horizontal-loops-d-scheme. -/
noncomputable def horizontalJetsMap : Z.horizontalJets x → Z.horizontalJets (x.map g) :=
  (x.diskMap g).mapSections Z

/-- Base change `L_∇(Z)_x(R) → L_∇(Z)_{g x}(R')` along `g : R →ₐ[k] R'`.
See more: Arinkin et al., Proof of the geometric Langlands conjecture IV, §5.5.1, p. 41, unnumbered.
Catalogue: rt-con-local-spaces-horizontal-jets-horizontal-loops-d-scheme. -/
noncomputable def horizontalLoopsMap : Z.horizontalLoops x → Z.horizontalLoops (x.map g) :=
  (x.puncturedDiskMap g).mapSections Z

variable (c) (R) in
/-- `X_R = X × Spec R = Spec (A ⊗[k] R)` with `∇ = ∂ ⊗ 1`.
See more: Arinkin et al., Proof of the geometric Langlands conjecture IV, §5.5.2–5.5.3, p. 41.
Catalogue: rt-con-relative-spaces-horizontal-jets-loops-ran-restriction-map-s-. -/
noncomputable def curve : DAlgCat c where
  ring := CommRingCat.of (A ⊗[k] R)
  structureMap := Algebra.TensorProduct.includeLeftRingHom
  deriv := (c.deriv.toLinearMap.rTensor R).toAddMonoidHom
  deriv_mul a b := by
    change c.deriv.toLinearMap.rTensor R (a * b) = a * c.deriv.toLinearMap.rTensor R b +
      b * c.deriv.toLinearMap.rTensor R a
    induction a using TensorProduct.induction_on with
    | zero => simp only [zero_mul, map_zero, mul_zero, add_zero]
    | add a a' ha ha' => rw [add_mul, map_add, ha, ha', map_add]; ring
    | tmul a r =>
      induction b using TensorProduct.induction_on with
      | zero =>
        simp only [mul_zero, map_zero, LinearMap.rTensor_tmul, Derivation.coeFn_coe, zero_mul,
          add_zero]
      | add b b' hb hb' => rw [mul_add, map_add, hb, hb', map_add]; ring
      | tmul b r' =>
        simp only [Algebra.TensorProduct.tmul_mul_tmul, LinearMap.rTensor_tmul,
          Derivation.coeFn_coe, Derivation.leibniz, smul_eq_mul, TensorProduct.add_tmul]
        rw [mul_comm r' r]
  deriv_structureMap a := LinearMap.rTensor_tmul _ _ _ _

/-- Base change `X_R → X_{R'}`, `1 ⊗ g`.
See more: Arinkin et al., Proof of the geometric Langlands conjecture IV, §5.5.2–5.5.3, p. 41.
Catalogue: rt-con-relative-spaces-horizontal-jets-loops-ran-restriction-map-s-. -/
noncomputable def curveMap : curve c R ⟶ curve c R' where
  toRingHom := (Algebra.TensorProduct.map (AlgHom.id k A) g).toRingHom
  comp_structureMap := RingHom.ext fun a => by
    change Algebra.TensorProduct.map (AlgHom.id k A) g (a ⊗ₜ 1) = a ⊗ₜ 1
    simp only [Algebra.TensorProduct.map_tmul, AlgHom.coe_id, id_eq, map_one]
  map_deriv s := by
    change Algebra.TensorProduct.map (AlgHom.id k A) g (c.deriv.toLinearMap.rTensor R s) =
      c.deriv.toLinearMap.rTensor R' (Algebra.TensorProduct.map (AlgHom.id k A) g s)
    induction s using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add s s' hs hs' => rw [map_add, map_add, hs, hs', map_add, map_add]
    | tmul a r =>
      simp only [LinearMap.rTensor_tmul, Derivation.coeFn_coe, Algebra.TensorProduct.map_tmul,
        AlgHom.coe_id, id_eq]

end DAlgCat

variable {c}

/-- Restriction along `D_x → X_R` at a formal coordinate `x`: `a ⊗ r ↦ taylor a · r`, the Taylor
expansion at `x` (horizontal, as `d/dt` kills the constants `r`).
See more: Arinkin et al., Proof of the geometric Langlands conjecture IV, §5.5.2–5.5.3, p. 41.
Catalogue: rt-con-relative-spaces-horizontal-jets-loops-ran-restriction-map-s-. -/
noncomputable def FormalCoordinate.curveToDisk {R : Type u} [CommRing R] [Algebra k R]
    (x : FormalCoordinate c R) : DAlgCat.curve c R ⟶ x.disk where
  toRingHom := (Algebra.TensorProduct.productMap x.taylor
    ((Algebra.ofId R R⟦X⟧).restrictScalars k)).toRingHom
  comp_structureMap := RingHom.ext fun a => by
    change Algebra.TensorProduct.productMap x.taylor ((Algebra.ofId R R⟦X⟧).restrictScalars k)
      (a ⊗ₜ 1) = x.taylor a
    rw [Algebra.TensorProduct.productMap_apply_tmul, map_one, mul_one]
  map_deriv s := by
    change Algebra.TensorProduct.productMap x.taylor ((Algebra.ofId R R⟦X⟧).restrictScalars k)
        (c.deriv.toLinearMap.rTensor R s) =
      d⁄dX R (Algebra.TensorProduct.productMap x.taylor
        ((Algebra.ofId R R⟦X⟧).restrictScalars k) s)
    induction s using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero, map_zero]
    | add s s' hs hs' => rw [map_add, map_add, hs, hs', map_add, map_add]
    | tmul a r =>
      rw [LinearMap.rTensor_tmul, Algebra.TensorProduct.productMap_apply_tmul,
        Algebra.TensorProduct.productMap_apply_tmul, Derivation.coeFn_coe, x.taylor_deriv,
        Derivation.leibniz]
      change _ = x.taylor a • d⁄dX R (PowerSeries.C r) + _
      rw [derivative_C, smul_zero, zero_add, smul_eq_mul, mul_comm]

/-- The ideal `I_a ⊂ A ⊗[k] R` of the graph of `a : X_R → X`, kernel of `a' ⊗ r ↦ a(a') r`.
See more: Arinkin et al., Proof of the geometric Langlands conjecture IV, §5.5.2–5.5.3, p. 41.
Catalogue: rt-con-relative-spaces-horizontal-jets-loops-ran-restriction-map-s-. -/
def graphIdeal {R : Type u} [CommRing R] [Algebra k R] (a : A →ₐ[k] R) : Ideal (A ⊗[k] R) :=
  RingHom.ker (Algebra.TensorProduct.productMap a (AlgHom.id k R))

/-- The ideal `I_x = ∏_{a ∈ x} I_a` of the divisor `Γ_x ⊂ X_R` of `x ∈ Ran(R)` (the union of the
graphs; the product and the intersection have the same radical and the same adic topology).
See more: Arinkin et al., Proof of the geometric Langlands conjecture IV, §5.5.2–5.5.3, p. 41.
Catalogue: rt-con-relative-spaces-horizontal-jets-loops-ran-restriction-map-s-. -/
noncomputable def ranIdeal {R : Type u} [CommRing R] [Algebra k R] (x : RanPoints (A →ₐ[k] R)) :
    Ideal (A ⊗[k] R) :=
  ∏ a ∈ x.2.1.toFinset, graphIdeal a

/-- `x ↦ g ∘ x`, `Ran(R) → Ran(R')` along `g : R →ₐ[k] R'`.
See more: Arinkin et al., Proof of the geometric Langlands conjecture IV, §5.5.2–5.5.3, p. 41.
Catalogue: rt-con-relative-spaces-horizontal-jets-loops-ran-restriction-map-s-. -/
def ranMap {R R' : Type u} [CommRing R] [Algebra k R] [CommRing R'] [Algebra k R']
    (g : R →ₐ[k] R') (x : RanPoints (A →ₐ[k] R)) : RanPoints (A →ₐ[k] R') :=
  RanPoints.map (fun a : A →ₐ[k] R => g.comp a) x

variable (c)

/-- `D_x`, `D_x − x`, `X_R − x` for `x ∈ Ran(R)`, with the restrictions
`D_x − x → D_x → X_R`, `D_x − x → X_R − x → X_R` (the square commutes), characterised by:
`O(X_R − x)` is universal among horizontal `O(X_R)`-algebras in which `I_x` becomes the unit
ideal; `O(D_x)` is the `I_x`-adic completion of `O(X_R) = A ⊗[k] R`, compatibly with
`X_R → D_x`; `O(D_x − x)` is universal among horizontal `O(D_x)`-algebras in which `I_x` becomes
the unit ideal. With base change along `g : R →ₐ[k] R'` and, at `x = {x₀}` with a formal
coordinate, `D_x ≅ x₀.disk` and `D_x − x ≅ x₀.puncturedDisk`, compatibly with `X_R → D_x`
(which becomes the Taylor expansion `x₀.curveToDisk`) and with `D_x − x → D_x` (which becomes
`x₀.diskToPuncturedDisk`); these two fields make the singleton isomorphisms unique.
See more: Arinkin et al., Proof of the geometric Langlands conjecture IV, §5.5.2–5.5.3, p. 41.
Catalogue: rt-con-relative-spaces-horizontal-jets-loops-ran-restriction-map-s-. -/
structure RanDiskData where
  /-- `D_x`, the formal completion of `X_R` along the graph of `x`. -/
  disk (R : Type u) [CommRing R] [Algebra k R] : RanPoints (A →ₐ[k] R) → DAlgCat c
  /-- `D_x − x`. -/
  puncturedDisk (R : Type u) [CommRing R] [Algebra k R] : RanPoints (A →ₐ[k] R) → DAlgCat c
  /-- `X_R − x`. -/
  complement (R : Type u) [CommRing R] [Algebra k R] : RanPoints (A →ₐ[k] R) → DAlgCat c
  /-- Restriction along `X_R − x → X_R`. -/
  curveRestrict (R : Type u) [CommRing R] [Algebra k R] (x : RanPoints (A →ₐ[k] R)) :
    DAlgCat.curve c R ⟶ complement R x
  /-- Restriction along `D_x → X_R`. -/
  diskRestrict (R : Type u) [CommRing R] [Algebra k R] (x : RanPoints (A →ₐ[k] R)) :
    DAlgCat.curve c R ⟶ disk R x
  /-- Restriction along `D_x − x → D_x`. -/
  puncture (R : Type u) [CommRing R] [Algebra k R] (x : RanPoints (A →ₐ[k] R)) :
    disk R x ⟶ puncturedDisk R x
  /-- Restriction along `D_x − x → X_R − x`. -/
  complementRestrict (R : Type u) [CommRing R] [Algebra k R] (x : RanPoints (A →ₐ[k] R)) :
    complement R x ⟶ puncturedDisk R x
  restrict_comm (R : Type u) [CommRing R] [Algebra k R] (x : RanPoints (A →ₐ[k] R)) :
    curveRestrict R x ≫ complementRestrict R x = diskRestrict R x ≫ puncture R x
  map_curveRestrict (R : Type u) [CommRing R] [Algebra k R] (x : RanPoints (A →ₐ[k] R)) :
    Ideal.map (curveRestrict R x).toRingHom (ranIdeal x) = ⊤
  complement_universal (R : Type u) [CommRing R] [Algebra k R] (x : RanPoints (A →ₐ[k] R))
    (T : DAlgCat c) (f : DAlgCat.curve c R ⟶ T) (hf : Ideal.map f.toRingHom (ranIdeal x) = ⊤) :
    ∃! h : complement R x ⟶ T, curveRestrict R x ≫ h = f
  /-- `O(D_x)` is the `I_x`-adic completion of `A ⊗[k] R`. -/
  diskEquiv (R : Type u) [CommRing R] [Algebra k R] (x : RanPoints (A →ₐ[k] R)) :
    (disk R x).ring ≃+* AdicCompletion (ranIdeal x) (A ⊗[k] R)
  diskEquiv_diskRestrict (R : Type u) [CommRing R] [Algebra k R] (x : RanPoints (A →ₐ[k] R)) :
    (diskEquiv R x).toRingHom.comp (diskRestrict R x).toRingHom =
      algebraMap (A ⊗[k] R) (AdicCompletion (ranIdeal x) (A ⊗[k] R))
  map_puncture (R : Type u) [CommRing R] [Algebra k R] (x : RanPoints (A →ₐ[k] R)) :
    Ideal.map (diskRestrict R x ≫ puncture R x).toRingHom (ranIdeal x) = ⊤
  puncturedDisk_universal (R : Type u) [CommRing R] [Algebra k R]
    (x : RanPoints (A →ₐ[k] R)) (T : DAlgCat c) (f : disk R x ⟶ T)
    (hf : Ideal.map (diskRestrict R x ≫ f).toRingHom (ranIdeal x) = ⊤) :
    ∃! h : puncturedDisk R x ⟶ T, puncture R x ≫ h = f
  /-- Base change `D_x → D_{g x}`. -/
  diskMap {R R' : Type u} [CommRing R] [Algebra k R] [CommRing R'] [Algebra k R']
    (g : R →ₐ[k] R') (x : RanPoints (A →ₐ[k] R)) : disk R x ⟶ disk R' (ranMap g x)
  /-- Base change `D_x − x → D_{g x} − g x`. -/
  puncturedDiskMap {R R' : Type u} [CommRing R] [Algebra k R] [CommRing R'] [Algebra k R']
    (g : R →ₐ[k] R') (x : RanPoints (A →ₐ[k] R)) :
    puncturedDisk R x ⟶ puncturedDisk R' (ranMap g x)
  /-- Base change `X_R − x → X_{R'} − g x`. -/
  complementMap {R R' : Type u} [CommRing R] [Algebra k R] [CommRing R'] [Algebra k R']
    (g : R →ₐ[k] R') (x : RanPoints (A →ₐ[k] R)) : complement R x ⟶ complement R' (ranMap g x)
  diskRestrict_diskMap {R R' : Type u} [CommRing R] [Algebra k R] [CommRing R'] [Algebra k R']
    (g : R →ₐ[k] R') (x : RanPoints (A →ₐ[k] R)) :
    diskRestrict R x ≫ diskMap g x = DAlgCat.curveMap g ≫ diskRestrict R' (ranMap g x)
  puncture_puncturedDiskMap {R R' : Type u} [CommRing R] [Algebra k R] [CommRing R']
    [Algebra k R'] (g : R →ₐ[k] R') (x : RanPoints (A →ₐ[k] R)) :
    puncture R x ≫ puncturedDiskMap g x = diskMap g x ≫ puncture R' (ranMap g x)
  curveRestrict_complementMap {R R' : Type u} [CommRing R] [Algebra k R] [CommRing R']
    [Algebra k R'] (g : R →ₐ[k] R') (x : RanPoints (A →ₐ[k] R)) :
    curveRestrict R x ≫ complementMap g x = DAlgCat.curveMap g ≫ curveRestrict R' (ranMap g x)
  /-- At `x = {x₀}`, `D_x` is the formal disk of the formal coordinate `x₀`. -/
  diskSingleton (R : Type u) [CommRing R] [Algebra k R] (x₀ : FormalCoordinate c R) :
    disk R (RanPoints.singleton x₀.point) ≅ x₀.disk
  /-- At `x = {x₀}`, `D_x − x` is the punctured formal disk of `x₀`. -/
  puncturedDiskSingleton (R : Type u) [CommRing R] [Algebra k R] (x₀ : FormalCoordinate c R) :
    puncturedDisk R (RanPoints.singleton x₀.point) ≅ x₀.puncturedDisk
  /-- At `x = {x₀}`, `X_R → D_x ≅ x₀.disk` is the Taylor expansion at `x₀`. -/
  diskRestrict_diskSingleton (R : Type u) [CommRing R] [Algebra k R]
    (x₀ : FormalCoordinate c R) :
    diskRestrict R (RanPoints.singleton x₀.point) ≫ (diskSingleton R x₀).hom = x₀.curveToDisk
  /-- At `x = {x₀}`, the singleton isomorphisms intertwine `D_x − x → D_x` with
  `R⟦t⟧ → R⸨t⸩`. -/
  puncture_puncturedDiskSingleton (R : Type u) [CommRing R] [Algebra k R]
    (x₀ : FormalCoordinate c R) :
    puncture R (RanPoints.singleton x₀.point) ≫ (puncturedDiskSingleton R x₀).hom =
      (diskSingleton R x₀).hom ≫ x₀.diskToPuncturedDisk

namespace RanDiskData
variable {c} (D : RanDiskData c) (Z : DAlgCat c) (R : Type u) [CommRing R] [Algebra k R]

/-- `L^+_∇(Z)_Ran → Ran`: pairs `(x, σ)`, `σ` a horizontal section of `Z` over `D_x`.
See more: Arinkin et al., Proof of the geometric Langlands conjecture IV, §5.5.2–5.5.3, p. 41.
Catalogue: rt-con-relative-spaces-horizontal-jets-loops-ran-restriction-map-s-. -/
def horizontalJets : Type u := Σ x : RanPoints (A →ₐ[k] R), Z.sections (D.disk R x)

/-- `L_∇(Z)_Ran → Ran`: pairs `(x, σ)`, `σ` a horizontal section of `Z` over `D_x − x`.
See more: Arinkin et al., Proof of the geometric Langlands conjecture IV, §5.5.2–5.5.3, p. 41.
Catalogue: rt-con-relative-spaces-horizontal-jets-loops-ran-restriction-map-s-. -/
def horizontalLoops : Type u := Σ x : RanPoints (A →ₐ[k] R), Z.sections (D.puncturedDisk R x)

/-- `Sect_∇(X^gen, Z)_Ran → Ran`: pairs `(x, σ)`, `σ` a horizontal section of `Z` over `X_R − x`.
See more: Arinkin et al., Proof of the geometric Langlands conjecture IV, §5.5.2–5.5.3, p. 41.
Catalogue: rt-con-relative-spaces-horizontal-jets-loops-ran-restriction-map-s-. -/
def sectionsGen : Type u := Σ x : RanPoints (A →ₐ[k] R), Z.sections (D.complement R x)

/-- `s_{Z,Ran} : Sect_∇(X^gen, Z)_Ran → L_∇(Z)_Ran`, restriction along `D_x − x → X − x`.
See more: Arinkin et al., Proof of the geometric Langlands conjecture IV, §5.5.2–5.5.3, p. 41.
Catalogue: rt-con-relative-spaces-horizontal-jets-loops-ran-restriction-map-s-. -/
def restrict : D.sectionsGen Z R → D.horizontalLoops Z R := fun p =>
  ⟨p.1, (D.complementRestrict R p.1).mapSections Z p.2⟩

/-- The singleton comparison: over `x = {x₀}`, the fibre of `L^+_∇(Z)_Ran` is `L^+_∇(Z)_{x₀}`.
See more: Arinkin et al., Proof of the geometric Langlands conjecture IV, §5.5.2–5.5.3, p. 41.
Catalogue: rt-con-relative-spaces-horizontal-jets-loops-ran-restriction-map-s-. -/
noncomputable def sectionsDiskSingletonEquiv (x₀ : FormalCoordinate c R) :
    Z.sections (D.disk R (RanPoints.singleton x₀.point)) ≃ Z.horizontalJets x₀ :=
  ((DAlgCat.sectionsEquivHom _ _).trans
    ((D.diskSingleton R x₀).homToEquiv)).trans (DAlgCat.sectionsEquivHom _ _).symm

/-- The singleton comparison: over `x = {x₀}`, the fibre of `L_∇(Z)_Ran` is `L_∇(Z)_{x₀}`.
See more: Arinkin et al., Proof of the geometric Langlands conjecture IV, §5.5.2–5.5.3, p. 41.
Catalogue: rt-con-relative-spaces-horizontal-jets-loops-ran-restriction-map-s-. -/
noncomputable def sectionsPuncturedDiskSingletonEquiv (x₀ : FormalCoordinate c R) :
    Z.sections (D.puncturedDisk R (RanPoints.singleton x₀.point)) ≃ Z.horizontalLoops x₀ :=
  ((DAlgCat.sectionsEquivHom _ _).trans
    ((D.puncturedDiskSingleton R x₀).homToEquiv)).trans (DAlgCat.sectionsEquivHom _ _).symm

variable {Z} {Y : DAlgCat c} (f : DAlgCat.Hom Y Z)

/-- The relative space of horizontal sections `Sect_∇(X^gen, Z/Y)_Ran`
for `Z → Y` (`f : B_Y → B_Z`): triples `(x, σ_Z, σ_Y)` with `σ_Z ∘ f = σ_Y|_{X − x}`.
See more: Arinkin et al., Proof of the geometric Langlands conjecture IV, §5.6.1–5.6.2, p. 41–42.
Catalogue: rt-con-relative-space-horizontal-sections-sect-ran-functor-indcoh-r. -/
def relSections : Type u :=
  Σ x : RanPoints (A →ₐ[k] R), {q : Z.sections (D.complement R x) ×
    Y.sections (DAlgCat.curve c R) //
    q.1.1.comp f.toRingHom = (D.curveRestrict R x).toRingHom.comp q.2.1}

/-- `π_Ran : Sect_∇(X^gen, Z/Y)_Ran → Sect_∇(X, Y)`.
See more: Arinkin et al., Proof of the geometric Langlands conjecture IV, §5.6.1–5.6.2, p. 41–42.
Catalogue: rt-con-relative-space-horizontal-sections-sect-ran-functor-indcoh-r. -/
def piRan : D.relSections R f → Y.sections (DAlgCat.curve c R) := fun p => p.2.1.2

end RanDiskData

end AlgebraicGeometry
