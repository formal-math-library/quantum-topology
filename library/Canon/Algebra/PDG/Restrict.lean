/-
Restriction of p-DG modules along morphisms of p-DG algebras.
-/
import Canon.Algebra.PDG.Module
import Canon.Lemmas.PDG.Homotopy
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.CategoryTheory.Functor.Derived.LeftDerived

/-!
# Restriction and twisted restriction of p-DG modules

A morphism `φ : B → A` of p-DG algebras, which need not be unital, turns a p-DG module `M` over `A`
into the p-DG module `φ 1 • M` over `B`.
For an element `c` of `A` of the degree of the differential that commutes with the image of `φ`
one may add `m ↦ c m` to the differential: this is the restriction along the bimodule `A` whose
generator has the differential `c`.

## Main definitions

* `PDG.AlgHom`: a morphism of p-DG algebras, not necessarily unital.
* `PDG.IsTwist φ c`: the element `c` may be used to twist the restriction along `φ`.
* `PDG.twistedBimoduleTensor φ hc`: tensoring with the twisted bimodule, on p-DG modules.
* `PDG.restrictDerived φ`: the restriction, a functor on derived categories.
* `PDG.IsDerivedTwistedRestriction φ hc F`: `F` is the derived twisted restriction.
-/

noncomputable section

open CategoryTheory

namespace PDG

universe u

variable {k : Type u} [CommRing k] {p : ℕ} [Fact p.Prime] [CharP k p] {δ : ℤ}

/-- A morphism of p-DG algebras: a homomorphism of algebras of degree zero that commutes with the
differentials. It need not be unital and sends `1` to an idempotent. A morphism from `B` to `A`
gives the derived tensor product with `A` over `B`, the induction
(`PDG.isInduction_iff_exists_barResolution`).

See more: khovanov-qi-approach-categorification-some p.22
See more: khovanov-qi-approach-categorification-some p.44
See more: khovanov-qi-approach-categorification-some p.51 -/
structure AlgHom (B A : Alg k p δ) where
  /-- The homomorphism of algebras. -/
  toNonUnitalAlgHom : B.carrier →ₙₐ[k] A.carrier
  /-- It has degree zero. -/
  map_mem : ∀ i, ∀ b ∈ B.grading i, toNonUnitalAlgHom b ∈ A.grading i
  /-- It commutes with the differentials. -/
  map_d : ∀ b, toNonUnitalAlgHom (B.d b) = A.d (toNonUnitalAlgHom b)

namespace AlgHom

variable {A B : Alg k p δ} (φ : AlgHom B A)

omit [Fact p.Prime] [CharP k p] in
/-- The image of `1` is idempotent and fixes the image on the left. -/
theorem map_one_mul (b : B.carrier) :
    φ.toNonUnitalAlgHom 1 * φ.toNonUnitalAlgHom b = φ.toNonUnitalAlgHom b := by
  rw [← map_mul, one_mul]

omit [Fact p.Prime] [CharP k p] in
/-- The differential kills the image of `1`. -/
theorem d_map_one : A.d (φ.toNonUnitalAlgHom 1) = 0 := by
  rw [← φ.map_d, show B.d 1 = 0 by simpa using B.isPDGAlgebra.leibniz 1 1, map_zero]

/-- A morphism with `φ 1 = 1` as a homomorphism of unital algebras. -/
def toUnital (h : φ.toNonUnitalAlgHom 1 = 1) : B.carrier →ₐ[k] A.carrier :=
  _root_.AlgHom.ofLinearMap
    { toFun := φ.toNonUnitalAlgHom
      map_add' := map_add φ.toNonUnitalAlgHom
      map_smul' := map_smul φ.toNonUnitalAlgHom }
    h (map_mul φ.toNonUnitalAlgHom)

end AlgHom

variable {A B : Alg k p δ}

/-- The element `c` of `A` twists the restriction along `φ`: the algebra `A`, with `B` acting on
the left through `φ`, `A` on the right and the differential `x ↦ ∂ x + c x`, is a p-DG bimodule.
Equivalently, there is a p-DG bimodule that is `A` with a generator of degree zero whose
differential is `c` times it (`Checks.PDGBimodule.isTwist_iff_exists_isTwisted`). For the inclusion
of `NH_n ⊗ NH_m` in `NH_{n+m}` the element `m (x_1 + ⋯ + x_n)` of the source is a twist
(`Checks.TwistedNilHecke.isTwist_sum_dot`).

See more: khovanov-qi-approach-categorification-some p.53
Convention: `φ` is unital, as the inclusions of the source; the bimodule is `A` itself with the generator `1` in degree zero and `∂ 1 = c`; as it has no other data it is given by this condition on `c`, the Leibniz rule on the right being automatic; the source has `c = m e₁`. -/
structure IsTwist (φ : AlgHom B A) (c : A.carrier) : Prop where
  /-- The morphism is unital. -/
  map_one : φ.toNonUnitalAlgHom 1 = 1
  /-- The differential of the bimodule has degree `δ`. -/
  map_mem : ∀ i, ∀ x ∈ A.grading i, A.d x + c * x ∈ A.grading (i + δ)
  /-- It obeys the Leibniz rule for the action of `B`. -/
  map_mul : ∀ b x, A.d (φ.toNonUnitalAlgHom b * x) + c * (φ.toNonUnitalAlgHom b * x) =
    φ.toNonUnitalAlgHom (B.d b) * x + φ.toNonUnitalAlgHom b * (A.d x + c * x)
  /-- It is `p`-nilpotent. -/
  pow_eq_zero : (A.d + LinearMap.mulLeft k c) ^ p = 0

omit [Fact p.Prime] [CharP k p] in
/-- The element `c` is the differential of the generator `1`, of the degree of the differential. -/
theorem IsTwist.mem {φ : AlgHom B A} {c : A.carrier} (hc : IsTwist φ c) : c ∈ A.grading δ := by
  have h1 : A.d 1 = 0 := by simpa using A.isPDGAlgebra.leibniz 1 1
  simpa [h1] using hc.map_mem 0 1 A.isPDGAlgebra.graded.one_mem

omit [Fact p.Prime] [CharP k p] in
/-- The element `c` commutes with the image of `φ`. -/
theorem IsTwist.commute {φ : AlgHom B A} {c : A.carrier} (hc : IsTwist φ c) (b : B.carrier) :
    Commute c (φ.toNonUnitalAlgHom b) := by
  have h1 : A.d 1 = 0 := by simpa using A.isPDGAlgebra.leibniz 1 1
  show c * φ.toNonUnitalAlgHom b = φ.toNonUnitalAlgHom b * c
  simpa [h1, φ.map_d] using hc.map_mul b 1

omit [Fact p.Prime] [CharP k p] in
/-- The twisted differential applied `p` times to the generator gives zero. -/
theorem IsTwist.pow_apply_one {φ : AlgHom B A} {c : A.carrier} (hc : IsTwist φ c) :
    ((A.d + LinearMap.mulLeft k c) ^ p) 1 = 0 := by
  rw [hc.pow_eq_zero, LinearMap.zero_apply]

omit [Fact p.Prime] [CharP k p] in
/-- Zero twists every unital morphism. -/
theorem IsTwist.zero (φ : AlgHom B A) [h : Fact (φ.toNonUnitalAlgHom 1 = 1)] :
    IsTwist φ (0 : A.carrier) where
  map_one := h.out
  map_mem i x hx := by simpa using A.isPDGAlgebra.map_mem i x hx
  map_mul b x := by
    rw [φ.map_d, zero_mul, zero_mul, add_zero, add_zero]
    exact A.isPDGAlgebra.leibniz _ _
  pow_eq_zero := by
    rw [show LinearMap.mulLeft k (0 : A.carrier) = 0 from LinearMap.ext fun x => by simp,
      add_zero, A.isPDGAlgebra.pow_eq_zero]

namespace Mod

variable (M : Mod A) (c : A.carrier)

/-- The differential `m ↦ ∂ m + c m`. -/
def twistD : M.carrier →ₗ[k] M.carrier :=
  M.d + (DistribSMul.toLinearMap k M.carrier c)

omit [Fact p.Prime] [CharP k p] in
/-- The twisted differential of `m` is `∂ m + c m`. -/
theorem twistD_apply (m : M.carrier) : M.twistD c m = M.d m + c • m :=
  rfl

omit [Fact p.Prime] [CharP k p] in
/-- The iterates of the twisted differential. -/
theorem twistD_pow_apply (j : ℕ) (m : M.carrier) :
    (M.twistD c ^ j) m = ∑ i ∈ Finset.range (j + 1),
      (j.choose i) • (((A.d + LinearMap.mulLeft k c) ^ i) 1 • (M.d ^ (j - i)) m) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', Module.End.mul_apply, ih, map_sum, Finset.sum_range_succ' _ (j + 1)]
    have step : ∀ (a : A.carrier) (x : M.carrier),
        M.twistD c (a • x) = (A.d + LinearMap.mulLeft k c) a • x + a • M.d x := fun a x => by
      rw [twistD_apply, M.leibniz, LinearMap.add_apply, LinearMap.mulLeft_apply, add_smul, smul_smul]
      abel
    simp only [map_nsmul, step, smul_add, Finset.sum_add_distrib, ← Module.End.mul_apply,
      ← pow_succ', Nat.choose_succ_succ, add_smul]
    simp only [Nat.add_sub_add_right, Nat.choose_zero_right, one_smul, Nat.succ_eq_add_one]
    rw [add_assoc]
    refine congrArg₂ (· + ·) rfl ?_
    rw [Finset.sum_range_succ' _ j, Finset.sum_range_succ _ j,
      Nat.choose_eq_zero_of_lt j.lt_succ_self, zero_smul, add_zero, Nat.choose_zero_right, one_smul]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i hi => ?_) rfl
    rw [show j - (i + 1) + 1 = j - i by have := Finset.mem_range.1 hi; omega]

end Mod

/-- In characteristic `p` the twisted differential is `p`-nilpotent if it is so on `1`. -/
theorem Mod.twistD_pow (M : Mod A) {c : A.carrier}
    (h : ((A.d + LinearMap.mulLeft k c) ^ p) 1 = 0) : M.twistD c ^ p = 0 := by
  refine LinearMap.ext fun m => ?_
  rw [M.twistD_pow_apply, LinearMap.zero_apply]
  refine Finset.sum_eq_zero fun i hi => ?_
  rcases Nat.eq_zero_or_pos i with rfl | hpos
  · simp [M.pow_eq_zero]
  rcases eq_or_lt_of_le (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)) with rfl | hlt
  · simp [h]
  obtain ⟨a, ha⟩ := (Fact.out : p.Prime).dvd_choose_self hpos.ne' hlt
  rw [← Nat.cast_smul_eq_nsmul k, ha, Nat.cast_mul, CharP.cast_eq_zero, zero_mul, zero_smul]

/-- In characteristic `p` an element of the degree of the differential that commutes with the image
of `φ` is a twist if its twisted differential applied `p` times to `1` gives zero. -/
theorem IsTwist.of_pow_apply_one {φ : AlgHom B A} {c : A.carrier}
    (h1 : φ.toNonUnitalAlgHom 1 = 1) (hc : c ∈ A.grading δ)
    (hcomm : ∀ b, Commute c (φ.toNonUnitalAlgHom b)) (h : ((A.d + LinearMap.mulLeft k c) ^ p) 1 = 0) :
    IsTwist φ c where
  map_one := h1
  map_mem i x hx := add_mem (A.isPDGAlgebra.map_mem i x hx)
    (by simpa only [add_comm δ i] using A.isPDGAlgebra.graded.mul_mem hc hx)
  map_mul b x := by
    rw [A.isPDGAlgebra.leibniz, φ.map_d, ← mul_assoc, (hcomm b).eq, mul_add, mul_assoc, add_assoc]
  pow_eq_zero := by
    let R : Mod A :=
      { carrier := A.carrier
        grading := A.grading
        d := A.d
        isInternal := A.isPDGAlgebra.isInternal
        smul_mem := fun _ _ _ _ ha hm => A.isPDGAlgebra.graded.mul_mem ha hm
        map_mem := A.isPDGAlgebra.map_mem
        leibniz := A.isPDGAlgebra.leibniz
        pow_eq_zero := A.isPDGAlgebra.pow_eq_zero }
    exact R.twistD_pow h

namespace Mod

/-- The p-DG module over `B` on a p-DG module `M` over `A`, with `b` acting as `φ b` and with the
differential `m ↦ ∂ m + c m`: the tensor product over `A` of the twisted bimodule with `M`
(`Checks.PDGBimodule.exists_tensor_twistedRestrict`).

See more: khovanov-qi-approach-categorification-some p.53
Convention: this is the tensor product of `M` with the bimodule `A` whose generator has differential `c`; the morphism is unital, as the inclusions of the source, and `c = 0` gives its restriction. -/
def twistedRestrict (M : Mod A) (φ : AlgHom B A) (c : A.carrier) (hc : IsTwist φ c) : Mod B :=
  letI : _root_.Module B.carrier M.carrier := _root_.Module.compHom _ (φ.toUnital hc.map_one).toRingHom
  haveI : IsScalarTower k B.carrier M.carrier := ⟨fun r b m => by
    show φ.toNonUnitalAlgHom (r • b) • m = r • (φ.toNonUnitalAlgHom b • m)
    rw [map_smul, smul_assoc]⟩
  { carrier := M.carrier
    grading := M.grading
    d := M.twistD c
    isInternal := M.isInternal
    smul_mem := fun i j b m hb hm => M.smul_mem (φ.map_mem i b hb) hm
    map_mem := fun i m hm => add_mem (M.map_mem i m hm) (by
      have := M.smul_mem hc.mem hm
      rwa [add_comm] at this)
    leibniz := fun b m => by
      show M.twistD c (φ.toNonUnitalAlgHom b • m) = φ.toNonUnitalAlgHom (B.d b) • m + φ.toNonUnitalAlgHom b • M.twistD c m
      rw [twistD_apply, twistD_apply, M.leibniz, φ.map_d, smul_smul, (hc.commute b).eq, smul_add,
        ← smul_smul]
      abel
    pow_eq_zero := M.twistD_pow hc.pow_apply_one }

end Mod

variable (φ : AlgHom B A) {c : A.carrier} (hc : IsTwist φ c)

/-- Tensoring with the twisted bimodule, a functor on p-DG modules: `M` goes to
`M.twistedRestrict φ c hc`, which is `X ⊗ M` for the bimodule `X` that is `A` with `∂ 1 = c`
(`Checks.PDGBimodule.exists_tensor_twistedRestrict`). As a functor it is isomorphic to the tensor
functor `X ⊗ (-)` of every such bimodule (`PDG.nonempty_tensorFunctor_iso`).

See more: khovanov-qi-approach-categorification-some p.21
See more: khovanov-qi-approach-categorification-some p.53
Convention: the tensor functor `X ⊗ (-)` of p.21 for the twisted bimodule `X` of p.53, written on `M` itself, as `A ⊗ M = M`. -/
def twistedBimoduleTensor : Mod A ⥤ Mod B where
  obj M := M.twistedRestrict φ c hc
  map {M N} f :=
    { toLinearMap :=
        { toFun := fun m => f.toLinearMap m
          map_add' := fun x y => f.toLinearMap.map_add x y
          map_smul' := fun b m => f.toLinearMap.map_smul (φ.toNonUnitalAlgHom b) m }
      map_mem := f.map_mem
      map_d := fun (m : M.carrier) => by
        show f.toLinearMap (M.twistD c m) = N.twistD c (f.toLinearMap m)
        rw [Mod.twistD_apply, Mod.twistD_apply, map_add, f.map_d, map_smul] }

/-- Adding `c` to the differentials does not change the homotopy sum of a map linear over `A`. -/
theorem IsTwist.isNullHomotopic {M N : Mod A} {f : M.carrier → N.carrier}
    (hf : IsNullHomotopic A.carrier (M := M) (N := N) f) :
    IsNullHomotopic B.carrier (M := M.twistedRestrict φ c hc) (N := N.twistedRestrict φ c hc) f := by
  obtain ⟨h, hdeg, hh⟩ := hf
  refine ⟨{ toFun := fun m => h m
            map_add' := fun x y => h.map_add x y
            map_smul' := fun b m => h.map_smul (φ.toNonUnitalAlgHom b) m }, hdeg, fun (m : M.carrier) => (hh m).trans ?_⟩
  have hp : p.Prime := Fact.out
  have hpk : (p : k) = 0 := CharP.cast_eq_zero k p
  have e : ∀ (j : ℕ),
      (fun g : M.carrier →ₗ[k] N.carrier => N.d.comp g - g.comp M.d)^[j] (h.restrictScalars k) =
        (fun g : M.carrier →ₗ[k] N.carrier => (N.twistD c).comp g - g.comp (M.twistD c))^[j]
          (h.restrictScalars k) ∧
      ∀ (a : A.carrier) (m : M.carrier),
        (fun g : M.carrier →ₗ[k] N.carrier => N.d.comp g - g.comp M.d)^[j]
            (h.restrictScalars k) (a • m) =
          a • (fun g : M.carrier →ₗ[k] N.carrier => N.d.comp g - g.comp M.d)^[j]
            (h.restrictScalars k) m := by
    intro j
    induction j with
    | zero => exact ⟨rfl, fun a m => h.map_smul a m⟩
    | succ j ih =>
      simp only [Function.iterate_succ', Function.comp_apply]
      rw [← ih.1]
      refine ⟨LinearMap.ext fun m => ?_, fun a m => ?_⟩
      · simp only [LinearMap.sub_apply, LinearMap.comp_apply, Mod.twistD_apply, map_add, ih.2]
        abel
      · simp only [LinearMap.sub_apply, LinearMap.comp_apply, M.leibniz, map_add, ih.2, N.leibniz,
          smul_sub]
        abel
  have s₁ := PComplex.sum_homotopy_eq_iterate M.d N.d hp hpk (h.restrictScalars k)
  have s₂ := PComplex.sum_homotopy_eq_iterate (M.twistD c) (N.twistD c) hp hpk
    (h.restrictScalars k)
  have t : ∀ (dM : M.carrier →ₗ[k] M.carrier) (dN : N.carrier →ₗ[k] N.carrier),
      ∑ i ∈ Finset.range p, (dN ^ i) (h ((dM ^ (p - 1 - i)) m)) =
        (∑ i ∈ Finset.range p,
          (dN ^ (p - 1 - i)).comp ((h.restrictScalars k).comp (dM ^ i))) m := fun dM dN => by
    rw [← Finset.sum_range_reflect, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun i hi => ?_
    simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply]
    rw [show p - 1 - (p - 1 - i) = i by have := Finset.mem_range.1 hi; omega]
  refine (t M.d N.d).trans (Eq.trans ?_ (t (M.twistD c) (N.twistD c)).symm)
  rw [s₁, s₂, (e (p - 1)).1]

/-- Tensoring with the twisted bimodule respects homotopies, so it acts on homotopy categories. -/
def twistedBimoduleTensorHomotopy : HomotopyCategory A ⥤ HomotopyCategory B :=
  CategoryTheory.Quotient.lift _ (twistedBimoduleTensor φ hc ⋙ Quotient.functor (homotopic B))
    fun _ _ _ _ h => CategoryTheory.Quotient.sound _ (hc.isNullHomotopic φ h)

omit [Fact p.Prime] [CharP k p] in
/-- The differential twisted by zero is the differential. -/
theorem Mod.twistD_zero (M : Mod A) : M.twistD (0 : A.carrier) = M.d :=
  LinearMap.ext fun m => by rw [Mod.twistD_apply, zero_smul, add_zero]

namespace Mod

variable (M : Mod A)

/-- The part `φ 1 • M` of `M`. -/
def cut : Submodule k M.carrier :=
  LinearMap.eqLocus (DistribSMul.toLinearMap k M.carrier (φ.toNonUnitalAlgHom 1)) LinearMap.id

omit [Fact p.Prime] [CharP k p] in
/-- The part `φ 1 • M` holds the elements fixed by the idempotent `φ 1`. -/
theorem mem_cut {m : M.carrier} : m ∈ M.cut φ ↔ φ.toNonUnitalAlgHom 1 • m = m :=
  Iff.rfl

omit [Fact p.Prime] [CharP k p] in
/-- The differential commutes with the action of `φ 1`. -/
theorem d_map_one_smul (m : M.carrier) :
    M.d (φ.toNonUnitalAlgHom 1 • m) = φ.toNonUnitalAlgHom 1 • M.d m := by
  rw [M.leibniz, φ.d_map_one, zero_smul, zero_add]

omit [Fact p.Prime] [CharP k p] in
/-- The iterates of the differential commute with the action of `φ 1`. -/
theorem pow_map_one_smul (j : ℕ) (m : M.carrier) :
    (M.d ^ j) (φ.toNonUnitalAlgHom 1 • m) = φ.toNonUnitalAlgHom 1 • (M.d ^ j) m := by
  induction j with
  | zero => rfl
  | succ j ih => rw [pow_succ', Module.End.mul_apply, Module.End.mul_apply, ih, d_map_one_smul]

/-- The p-DG module `φ 1 • M` over `B`, with `b` acting as `φ b`. -/
def restrict : Mod B :=
  letI : _root_.Module B.carrier (M.cut φ) :=
    { smul := fun b m => ⟨φ.toNonUnitalAlgHom b • m.1, by
        rw [mem_cut, smul_smul, φ.map_one_mul]⟩
      one_smul := fun m => Subtype.ext m.2
      mul_smul := fun a b m => Subtype.ext (by
        show φ.toNonUnitalAlgHom (a * b) • m.1 = _
        rw [map_mul, ← smul_smul]
        rfl)
      smul_zero := fun b => Subtype.ext (smul_zero _)
      smul_add := fun b m n => Subtype.ext (smul_add _ m.1 n.1)
      add_smul := fun a b m => Subtype.ext (by
        show φ.toNonUnitalAlgHom (a + b) • m.1 = _
        rw [map_add, add_smul]
        rfl)
      zero_smul := fun m => Subtype.ext (by
        show φ.toNonUnitalAlgHom 0 • m.1 = 0
        rw [map_zero, zero_smul]) }
  haveI : IsScalarTower k B.carrier (M.cut φ) := ⟨fun r b m => Subtype.ext (by
    show φ.toNonUnitalAlgHom (r • b) • m.1 = r • (φ.toNonUnitalAlgHom b • m.1)
    rw [map_smul, smul_assoc])⟩
  { carrier := M.cut φ
    grading := fun i => (M.grading i).comap (M.cut φ).subtype
    d := M.d.restrict (p := M.cut φ) (q := M.cut φ) fun m hm => by
      rw [mem_cut, ← d_map_one_smul, (mem_cut φ M).1 hm]
    isInternal := by
      have h := (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).1 M.isInternal
      refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
        (iSupIndep_def.2 fun i => Submodule.disjoint_def.2 fun x hx hx' => Subtype.ext
          (Submodule.disjoint_def.1 (iSupIndep_def.1 h.1 i) x.1 hx ?_))
        (eq_top_iff.2 fun x _ => ?_)
      · have : (⨆ (l) (_ : l ≠ i), (M.grading l).comap (M.cut φ).subtype) ≤
            (⨆ (l) (_ : l ≠ i), M.grading l).comap (M.cut φ).subtype :=
          iSup₂_le fun l hl => Submodule.comap_mono (le_iSup₂_of_le l hl le_rfl)
        exact this hx'
      · let e : M.carrier →ₗ[k] M.cut φ :=
          (DistribSMul.toLinearMap k M.carrier (φ.toNonUnitalAlgHom 1)).codRestrict _ fun m => by
            show φ.toNonUnitalAlgHom 1 • φ.toNonUnitalAlgHom 1 • m = φ.toNonUnitalAlgHom 1 • m
            rw [smul_smul, φ.map_one_mul]
        have hle : (⨆ i, M.grading i) ≤ (⨆ i, (M.grading i).comap (M.cut φ).subtype).comap e :=
          iSup_le fun i m hm => Submodule.mem_iSup_of_mem i (by
            have := M.smul_mem (φ.map_mem 0 1 B.isPDGAlgebra.graded.one_mem) hm
            rwa [zero_add] at this)
        rw [show x = e x.1 from Subtype.ext x.2.symm]
        exact hle (h.2 ▸ Submodule.mem_top)
    smul_mem := fun i j b m hb hm => M.smul_mem (φ.map_mem i b hb) hm
    map_mem := fun i m hm => M.map_mem i m.1 hm
    leibniz := fun b m => Subtype.ext (by
      show M.d (φ.toNonUnitalAlgHom b • m.1) =
        φ.toNonUnitalAlgHom (B.d b) • m.1 + φ.toNonUnitalAlgHom b • M.d m.1
      rw [M.leibniz, φ.map_d])
    pow_eq_zero := by
      refine LinearMap.ext fun m => Subtype.ext ?_
      rw [Module.End.pow_restrict p]
      exact LinearMap.congr_fun M.pow_eq_zero m.1 }

omit [Fact p.Prime] [CharP k p] in
/-- An element of `φ 1 • M` is fixed by `φ 1`. -/
theorem map_one_smul_coe (m : (M.restrict φ).carrier) :
    φ.toNonUnitalAlgHom 1 • m.1 = m.1 :=
  m.2

omit [Fact p.Prime] [CharP k p] in
/-- The iterates of the differential of `φ 1 • M` are those of the differential of `M`. -/
theorem restrict_d_pow (j : ℕ) (m : (M.restrict φ).carrier) :
    (((M.restrict φ).d ^ j) m).1 = (M.d ^ j) m.1 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ← ih]
    rfl

end Mod

/-- The restriction as a functor on p-DG modules. -/
def restrictMod : Mod A ⥤ Mod B where
  obj M := M.restrict φ
  map {M N} f :=
    { toLinearMap :=
        { toFun := fun m => ⟨f.toLinearMap m.1, by
          rw [Mod.mem_cut, ← map_smul, M.map_one_smul_coe φ m]⟩
          map_add' := fun x y => Subtype.ext (f.toLinearMap.map_add x.1 y.1)
          map_smul' := fun b m =>
            Subtype.ext (f.toLinearMap.map_smul (φ.toNonUnitalAlgHom b) m.1) }
      map_mem := fun i m hm => f.map_mem i m.1 hm
      map_d := fun m => Subtype.ext (f.map_d m.1) }

omit [Fact p.Prime] [CharP k p] in
/-- A null-homotopic map cut down by `φ 1` is null-homotopic over `B`. -/
theorem IsNullHomotopic.restrict {M N : Mod A} {f : M.carrier → N.carrier}
    (hf : IsNullHomotopic A.carrier (M := M) (N := N) f)
    {g : (M.restrict φ).carrier → (N.restrict φ).carrier} (hg : ∀ m, (g m).1 = f m.1) :
    IsNullHomotopic B.carrier (M := M.restrict φ) (N := N.restrict φ) g := by
  obtain ⟨h, hdeg, hh⟩ := hf
  refine ⟨{ toFun := fun m => ⟨h m.1, by
          rw [Mod.mem_cut, ← map_smul, M.map_one_smul_coe φ m]⟩
            map_add' := fun x y => Subtype.ext (h.map_add x.1 y.1)
            map_smul' := fun b m => Subtype.ext (h.map_smul (φ.toNonUnitalAlgHom b) m.1) },
    fun i m hm => hdeg i m.1 hm, fun m => Subtype.ext ?_⟩
  rw [hg, hh]
  refine Eq.trans ?_ (AddSubmonoidClass.coe_finsetSum _ _).symm
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [N.restrict_d_pow]
  exact congrArg _ (congrArg h (M.restrict_d_pow φ _ m).symm)

omit [Fact p.Prime] [CharP k p] in
/-- A map null-homotopic over the ground ring stays so when it is cut down by `φ 1`. -/
theorem IsNullHomotopic.cut {M N : Mod A} {f : M.carrier → N.carrier}
    (hf : IsNullHomotopic k (M := M) (N := N) f)
    {g : (M.restrict φ).carrier → (N.restrict φ).carrier}
    (hg : ∀ m, (g m).1 = φ.toNonUnitalAlgHom 1 • f m.1) :
    IsNullHomotopic k (M := M.restrict φ) (N := N.restrict φ) g := by
  obtain ⟨h, hdeg, hh⟩ := hf
  refine ⟨{ toFun := fun m => ⟨φ.toNonUnitalAlgHom 1 • h m.1, by
              rw [Mod.mem_cut, smul_smul, φ.map_one_mul]⟩
            map_add' := fun x y => Subtype.ext ((congrArg _ (h.map_add x.1 y.1)).trans
              (smul_add _ _ _))
            map_smul' := fun r m => Subtype.ext ((congrArg _ (h.map_smul r m.1)).trans
              (smul_comm _ r _)) },
    fun i m hm => ?_, fun m => Subtype.ext ?_⟩
  · have := N.smul_mem (φ.map_mem 0 1 B.isPDGAlgebra.graded.one_mem) (hdeg i m.1 hm)
    rwa [zero_add] at this
  rw [hg, hh, Finset.smul_sum]
  refine Eq.trans ?_ (AddSubmonoidClass.coe_finsetSum _ _).symm
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [N.restrict_d_pow]
  show _ = (N.d ^ i) (φ.toNonUnitalAlgHom 1 • h (((M.restrict φ).d ^ (p - 1 - i)) m).1)
  rw [N.pow_map_one_smul, M.restrict_d_pow]

/-- The restriction along `φ` as a functor on homotopy categories: the class of a morphism `f` goes
to that of its restriction to `φ 1 • M`.

See more: khovanov-qi-approach-categorification-some p.22 -/
def restrictHomotopy : HomotopyCategory A ⥤ HomotopyCategory B :=
  CategoryTheory.Quotient.lift _ (restrictMod φ ⋙ Quotient.functor (homotopic B))
    fun _ _ _ _ h => CategoryTheory.Quotient.sound _
      (IsNullHomotopic.restrict φ h fun _ => rfl)

omit [Fact p.Prime] [CharP k p] in
/-- Restriction along `φ` preserves quasi-isomorphisms. -/
theorem quasiIso_restrict {X Y : HomotopyCategory A} (f : X ⟶ Y) (hf : quasiIso A f) :
    quasiIso B ((restrictHomotopy φ).map f) := by
  obtain ⟨f, ⟨g, hg, hgd, h₁, h₂⟩, rfl⟩ := hf
  let g' : (Y.as.restrict φ).carrier →ₗ[k] (X.as.restrict φ).carrier :=
    { toFun := fun n => ⟨φ.toNonUnitalAlgHom 1 • g n.1, by
        rw [Mod.mem_cut, smul_smul, φ.map_one_mul]⟩
      map_add' := fun x y => Subtype.ext ((congrArg _ (g.map_add x.1 y.1)).trans
        (smul_add _ _ _))
      map_smul' := fun r x => Subtype.ext ((congrArg _ (g.map_smul r x.1)).trans
        (smul_comm _ r _)) }
  refine ⟨(restrictMod φ).map f, ⟨g', fun i n hn => ?_, fun n => Subtype.ext ?_,
    IsNullHomotopic.cut φ h₁ fun m => ?_, IsNullHomotopic.cut φ h₂ fun n => ?_⟩, rfl⟩
  · have := X.as.smul_mem (φ.map_mem 0 1 B.isPDGAlgebra.graded.one_mem) (hg i n.1 hn)
    rwa [zero_add] at this
  · exact (congrArg _ (hgd n.1)).trans (X.as.d_map_one_smul φ _).symm
  · show φ.toNonUnitalAlgHom 1 • g (f.toLinearMap m.1) - m.1 = _
    rw [smul_sub, X.as.map_one_smul_coe φ m]
  · show f.toLinearMap (φ.toNonUnitalAlgHom 1 • g n.1) - n.1 = _
    rw [smul_sub, map_smul, Y.as.map_one_smul_coe φ n]

/-- The restriction `φ_* : D(A) → D(B)` along `φ`: a p-DG module `M` goes to `φ 1 • M`, on which `b`
acts as `φ b`.

See more: khovanov-qi-approach-categorification-some p.22 -/
def restrictDerived : DerivedCategory A ⥤ DerivedCategory B :=
  Localization.Construction.lift (restrictHomotopy φ ⋙ (quasiIso B).Q)
    fun _ _ f hf => (quasiIso B).Q_inverts _ (quasiIso_restrict φ f hf)

/-- The functor `F : D(A) → D(B)` is the derived twisted restriction along `φ`: with some natural
map to the twisted restriction it is the left derived functor of that, the derived tensor product
with the bimodule `A` whose generator has the differential `c`. Over a field this holds exactly
when `F` is isomorphic to `M ↦ X ⊗_A p(M)`, where `X` is the twisted bimodule and `p` is a bar
resolution by modules with property (P) (`PDG.isDerivedTwistedRestriction_iff`). Over a field there
is such a functor for every twisting element, and only one up to isomorphism
(`PDG.exists_forall_isDerivedTwistedRestriction_iff`).

See more: khovanov-qi-approach-categorification-some p.55
Convention: the derived tensor product is taken as the left derived functor, which determines it up to isomorphism. -/
def IsDerivedTwistedRestriction (F : (quasiIso A).Localization ⥤ DerivedCategory B) : Prop :=
  ∃ θ : (quasiIso A).Q ⋙ F ⟶ twistedBimoduleTensorHomotopy φ hc ⋙ (quasiIso B).Q,
    F.IsLeftDerivedFunctor θ (quasiIso A)

end PDG
