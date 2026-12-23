/-
Quadratic extensions of a ring as torsors under the group of square roots of unity.
-/
import Canon.Lemmas.CharacterStack.SquareRootTorsor
import Mathlib.Algebra.QuadraticAlgebra.Basic

/-!
# Square roots of units as torsors

For an algebra `S` over a field of characteristic zero and a unit `u` of `S`, the algebra
`S[y] / (y ^ 2 - u)` is a torsor under `μ₂`, which acts by `y ↦ -y`.

* `QuadraticTorsor.torsor`: this torsor.
-/

noncomputable section

namespace QuadraticTorsor

open AffineGroup MonoidAlgebra SquareRootTorsor

open scoped TensorProduct

universe u

variable (k : Type u) [Field k] [CharZero k] {S : Type u} [CommRing S] [Algebra k S] (v : Sˣ)

/-- The algebra `S[y] / (y ^ 2 - v)`. -/
abbrev Cover : Type u :=
  QuadraticAlgebra S (v : S) 0

/-- The element `y`. -/
def root : Cover v :=
  ⟨0, 1⟩

/-- The involution `y ↦ -y`. -/
def conj : Cover v →ₐ[k] Cover v where
  toFun f := ⟨f.re, -f.im⟩
  map_one' := by
    ext
    · rfl
    · exact neg_zero
  map_mul' f g := by
    ext
    · simp
    · simp; ring
  map_zero' := by ext <;> simp
  map_add' f g := by ext <;> simp; ring
  commutes' c := by
    ext
    · rfl
    · exact neg_zero

/-- The structure map. -/
def str : S →ₐ[k] Cover v :=
  IsScalarTower.toAlgHom k S (Cover v)

omit [CharZero k] in
theorem conj_conj (f : Cover v) : conj k v (conj k v f) = f := by
  ext <;> simp [conj]

omit [CharZero k] in
theorem conj_str (r : S) : conj k v (str k v r) = str k v r := by
  ext <;> simp [conj, str]

omit [CharZero k] in
theorem eq_str_add_str_mul_root (f : Cover v) :
    f = str k v f.re + str k v f.im * root v := by
  ext <;> simp [str, root]

omit [CharZero k] in
theorem root_mul_root : root v * root v = str k v (v : S) := by
  ext <;> simp [str, root]

/-- The coaction of `μ₂`. -/
def coact : Cover v →ₐ[k] Cover v ⊗[k] MuTwo k where
  toFun f := f ⊗ₜ ePlus k + conj k v f ⊗ₜ eMinus k
  map_one' := by
    rw [map_one, ← TensorProduct.tmul_add, ePlus_add_eMinus, Algebra.TensorProduct.one_def]
  map_mul' a b := by
    rw [map_mul]
    simp only [add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, ePlus_mul_ePlus,
      eMinus_mul_eMinus, ePlus_mul_eMinus, mul_comm (eMinus k) (ePlus k), TensorProduct.tmul_zero,
      add_zero, zero_add]
  map_zero' := by simp
  map_add' a b := by
    simp only [map_add, TensorProduct.add_tmul]
    abel
  commutes' c := by
    rw [AlgHom.commutes, ← TensorProduct.tmul_add, ePlus_add_eMinus,
      Algebra.TensorProduct.algebraMap_apply]

theorem coact_apply (f : Cover v) :
    coact k v f = f ⊗ₜ ePlus k + conj k v f ⊗ₜ eMinus k :=
  rfl

theorem coact_coassoc (f : Cover v) :
    TensorProduct.assoc k (Cover v) (MuTwo k) (MuTwo k)
        ((coact k v).toLinearMap.rTensor (MuTwo k) (coact k v f)) =
      (Coalgebra.comul (R := k) (A := MuTwo k)).lTensor (Cover v) (coact k v f) := by
  simp only [coact_apply, map_add, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
    AlgHom.toLinearMap_apply, TensorProduct.add_tmul, TensorProduct.assoc_tmul, conj_conj,
    comul_ePlus, comul_eMinus, TensorProduct.tmul_add]
  abel

theorem coact_counit (f : Cover v) :
    (Coalgebra.counit (R := k) (A := MuTwo k)).lTensor (Cover v) (coact k v f) =
      f ⊗ₜ[k] (1 : k) := by
  have h := (sign_isGroupLike k).counit_eq_one
  simp only [coact_apply, map_add, LinearMap.lTensor_tmul, ePlus, eMinus, map_smul, map_sub,
    Bialgebra.counit_one, h, sub_self, smul_zero, TensorProduct.tmul_zero, add_zero]
  norm_num

theorem coact_str (r : S) : coact k v (str k v r) = str k v r ⊗ₜ[k] 1 := by
  rw [coact_apply, conj_str, ← TensorProduct.tmul_add, ePlus_add_eMinus]

theorem canonicalMap_coact_tmul (a b : Cover v) :
    canonicalMap (coact k v) (a ⊗ₜ b) =
      (a * b) ⊗ₜ ePlus k + (a * conj k v b) ⊗ₜ eMinus k := by
  simp [canonicalMap, coact_apply, mul_add]

theorem canonicalMap_coact_surjective : Function.Surjective (canonicalMap (coact k v)) := by
  have hy : conj k v (root v * str k v ((v⁻¹ : Sˣ) : S)) =
      -(root v * str k v ((v⁻¹ : Sˣ) : S)) := by
    ext <;> simp [conj, root, str]
  have hu : root v * (root v * str k v ((v⁻¹ : Sˣ) : S)) = 1 := by
    rw [← mul_assoc, root_mul_root k, ← map_mul, Units.mul_inv, map_one]
  have h2 : canonicalMap (coact k v) (root v ⊗ₜ (root v * str k v ((v⁻¹ : Sˣ) : S))) =
      (1 : Cover v) ⊗ₜ ePlus k - 1 ⊗ₜ eMinus k := by
    rw [canonicalMap_coact_tmul, hy, mul_neg, hu, TensorProduct.neg_tmul, sub_eq_add_neg]
  have hsign : ∀ g : Multiplicative (ZMod 2),
      (1 : Cover v) ⊗ₜ[k] of k _ g ∈ (canonicalMap (coact k v)).range := by
    intro g
    have hg : g = 1 ∨ g = Multiplicative.ofAdd (1 : ZMod 2) := by
      revert g
      decide
    rcases hg with rfl | rfl
    · exact ⟨1, by rw [map_one, map_one, Algebra.TensorProduct.one_def]⟩
    · refine ⟨root v ⊗ₜ (root v * str k v ((v⁻¹ : Sˣ) : S)), ?_⟩
      change canonicalMap (coact k v) _ = _
      rw [h2, ← TensorProduct.tmul_sub, ePlus_sub_eMinus]
      rfl
  have hall : ∀ h : MuTwo k, (1 : Cover v) ⊗ₜ[k] h ∈ (canonicalMap (coact k v)).range := by
    intro h
    induction h using MonoidAlgebra.induction_on with
    | of g => exact hsign g
    | add x y hx hy => rw [TensorProduct.tmul_add]; exact add_mem hx hy
    | smul r x hx =>
      rw [TensorProduct.tmul_smul]
      exact Subalgebra.smul_mem _ hx r
  intro z
  change z ∈ (canonicalMap (coact k v)).range
  induction z using TensorProduct.induction_on with
  | zero => exact zero_mem _
  | tmul a h =>
    have e : a ⊗ₜ[k] h = canonicalMap (coact k v) (a ⊗ₜ[k] 1) * ((1 : Cover v) ⊗ₜ[k] h) := by
      rw [canonicalMap_coact_tmul, map_one, mul_one, ← TensorProduct.tmul_add, ePlus_add_eMinus,
        Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rw [e]
    exact mul_mem ⟨_, rfl⟩ (hall h)
  | add x y hx hy => exact add_mem hx hy

/-- The ideal of the fibre square of the cover. -/
def fibreIdeal : Ideal (Cover v ⊗[k] Cover v) :=
  Ideal.span (Set.range fun r : S =>
    str k v r ⊗ₜ[k] (1 : Cover v) - (1 : Cover v) ⊗ₜ[k] str k v r)

omit [CharZero k] in
theorem exists_sub_mem_fibreIdeal (x : Cover v ⊗[k] Cover v) :
    ∃ a b : Cover v, x - (a ⊗ₜ[k] 1 + b ⊗ₜ[k] root v) ∈ fibreIdeal k v := by
  induction x using TensorProduct.induction_on with
  | zero => exact ⟨0, 0, by simp⟩
  | tmul c d =>
    refine ⟨c * str k v d.re, c * str k v d.im, ?_⟩
    have hmem : ∀ r, str k v r ⊗ₜ[k] (1 : Cover v) - (1 : Cover v) ⊗ₜ[k] str k v r ∈
        fibreIdeal k v := fun r => Ideal.subset_span ⟨r, rfl⟩
    have e : c ⊗ₜ[k] d -
        ((c * str k v d.re) ⊗ₜ[k] 1 + (c * str k v d.im) ⊗ₜ[k] root v) =
        -((c ⊗ₜ[k] 1) *
            (str k v d.re ⊗ₜ[k] (1 : Cover v) - (1 : Cover v) ⊗ₜ[k] str k v d.re)) -
          (c ⊗ₜ[k] root v) *
            (str k v d.im ⊗ₜ[k] (1 : Cover v) - (1 : Cover v) ⊗ₜ[k] str k v d.im) := by
      rw [show c ⊗ₜ[k] d = c ⊗ₜ[k] (str k v d.re + str k v d.im * root v) from
        congrArg (c ⊗ₜ[k] ·) (eq_str_add_str_mul_root k v d)]
      simp only [mul_sub, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one,
        TensorProduct.tmul_add, mul_comm (root v) (str k v d.im)]
      abel
    rw [e]
    exact Ideal.sub_mem _ (neg_mem (Ideal.mul_mem_left _ _ (hmem _)))
      (Ideal.mul_mem_left _ _ (hmem _))
  | add y z hy hz =>
    obtain ⟨a, b, h⟩ := hy
    obtain ⟨a', b', h'⟩ := hz
    refine ⟨a + a', b + b', ?_⟩
    have e : y + z - ((a + a') ⊗ₜ[k] 1 + (b + b') ⊗ₜ[k] root v) =
        (y - (a ⊗ₜ[k] 1 + b ⊗ₜ[k] root v)) + (z - (a' ⊗ₜ[k] 1 + b' ⊗ₜ[k] root v)) := by
      simp only [TensorProduct.add_tmul]
      abel
    rw [e]
    exact add_mem h h'

theorem ker_canonicalMap_coact :
    RingHom.ker (canonicalMap (coact k v)) = fibreIdeal k v := by
  have hI : fibreIdeal k v ≤ RingHom.ker (canonicalMap (coact k v)) := by
    rw [fibreIdeal, Ideal.span_le]
    rintro _ ⟨r, rfl⟩
    change canonicalMap (coact k v) _ = 0
    rw [map_sub, canonicalMap_coact_tmul, canonicalMap_coact_tmul, conj_str, map_one, one_mul,
      mul_one, sub_self]
  refine le_antisymm (fun x hx => ?_) hI
  obtain ⟨a, b, hab⟩ := exists_sub_mem_fibreIdeal k v x
  suffices a = 0 ∧ b = 0 by simpa [this.1, this.2] using hab
  have h0 : canonicalMap (coact k v) (a ⊗ₜ[k] 1 + b ⊗ₜ[k] root v) = 0 := by
    have := hI hab
    rw [RingHom.mem_ker, map_sub, (hx : canonicalMap (coact k v) x = 0), zero_sub,
      neg_eq_zero] at this
    exact this
  let χ : k → (MonoidAlgebra k (Multiplicative (ZMod 2)) →ₗ[k] k) := fun c =>
    Finsupp.linearCombination k (fun g : Multiplicative (ZMod 2) => if g = 1 then 1 else c) ∘ₗ
      (MonoidAlgebra.coeffLinearEquiv k).toLinearMap
  have hone : ∀ c, χ c 1 = 1 := fun c => by simp [χ, MonoidAlgebra.one_def]
  have hsgn : ∀ c, χ c (sign k) = c := fun c => by simp [χ, sign]
  have hroot : conj k v (root v) = -root v := by ext <;> simp [conj, root]
  have hev : ∀ c, ((TensorProduct.rid k (Cover v)).toLinearMap ∘ₗ (χ c).lTensor (Cover v))
      (canonicalMap (coact k v) (a ⊗ₜ[k] 1 + b ⊗ₜ[k] root v)) =
        ((2 : k)⁻¹ * (1 + c)) • (a + b * root v) +
          ((2 : k)⁻¹ * (1 - c)) • (a - b * root v) := fun c => by
    rw [map_add, canonicalMap_coact_tmul, canonicalMap_coact_tmul, map_one, mul_one, hroot,
      mul_neg]
    simp only [map_add, LinearMap.coe_comp, Function.comp_apply, LinearMap.lTensor_tmul,
      LinearEquiv.coe_coe, TensorProduct.rid_tmul, ePlus, eMinus, map_smul, map_sub, hone, hsgn,
      smul_eq_mul]
    module
  have h1 := hev 1
  have h2 := hev (-1)
  rw [h0, map_zero] at h1 h2
  norm_num at h1 h2
  have hhalf : (2 : k) ≠ 0 := two_ne_zero
  have h2a : (2 : k) • a = 0 := by
    rw [two_smul, show a + a = (a + b * root v) + (a - b * root v) by abel, ← h1, ← h2, add_zero]
  obtain rfl : a = 0 := by rw [← inv_smul_smul₀ hhalf a, h2a, smul_zero]
  refine ⟨rfl, ?_⟩
  rw [zero_add] at h1
  calc b = b * root v * (root v * str k v ((v⁻¹ : Sˣ) : S)) := by
        rw [mul_assoc, ← mul_assoc (root v), root_mul_root k, ← map_mul, Units.mul_inv, map_one,
          mul_one]
    _ = 0 := by rw [← h1, zero_mul]

omit [CharZero k] in
theorem faithfullyFlat_str [Nontrivial S] : (str k v).toRingHom.FaithfullyFlat := by
  show (algebraMap S (Cover v)).FaithfullyFlat
  rw [RingHom.faithfullyFlat_algebraMap_iff]
  infer_instance

/-- The square roots of `v`, as a `μ₂`-torsor over `S`. -/
def torsor [Nontrivial S] : Torsor k (MuTwo k) S where
  carrier := Cover v
  str := str k v
  coact := coact k v
  coact_str := coact_str k v
  coassoc := coact_coassoc k v
  counit := coact_counit k v
  faithfullyFlat := faithfullyFlat_str k v
  canonicalMap_surjective := canonicalMap_coact_surjective k v
  ker_canonicalMap := ker_canonicalMap_coact k v

/-- A point of the torsor over `T` gives a square root of the image of `v`, and conversely. -/
theorem exists_section_iff [Nontrivial S] {T : Type u} [CommRing T] [Algebra k T]
    (f : S →ₐ[k] T) :
    (∃ p : (torsor k v).carrier →ₐ[k] T, p.comp (torsor k v).str = f) ↔
      ∃ z : T, z * z = f v := by
  constructor
  · rintro ⟨p, hp⟩
    let q : Cover v →ₐ[k] T := p
    have hq : ∀ r, q (str k v r) = f r := fun r => AlgHom.congr_fun hp r
    exact ⟨q (root v), by rw [← map_mul, root_mul_root k, hq]⟩
  · rintro ⟨z, hz⟩
    let _ : Algebra S T := f.toRingHom.toAlgebra
    have : IsScalarTower k S T := IsScalarTower.of_algebraMap_eq fun r => (f.commutes r).symm
    let L := QuadraticAlgebra.lift (R := S) (a := (v : S)) (b := 0)
      ⟨z, by simpa [Algebra.smul_def, RingHom.algebraMap_toAlgebra] using hz⟩
    exact ⟨L.restrictScalars k, AlgHom.ext fun r => L.commutes r⟩

end QuadraticTorsor

end
