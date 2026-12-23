/-
The relation matrix of a fibred class and a divisor of its first elementary ideal.
-/
import Canon.Lemmas.Alexander.McMullen.BorderedMinors
import Canon.Lemmas.Alexander.McMullen.RationalSplitting
import Canon.Lemmas.Alexander.MultiFox
import Canon.Lemmas.Alexander.MultiSplitExtension
import Canon.Lemmas.LaurentPolynomial.BreadthMul
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.RingTheory.Localization.FractionRing

/-!
# The first elementary ideal of a fibred class

Let `G` be a group with a surjection `ψ` to the integers whose kernel is given by generators `α`
and one relator `R` (possibly trivial), and let `pr` map `G` to a commutative group `H` over `ψ`.
The universal target of crossed homomorphisms over `pr` is presented by a square matrix: the
conjugation of the generators by a lift `m` of `1`, bordered by the relator.  This matrix has a
null vector on each side, and so a common divisor of its maximal proper minors whose
specialisation has breadth at least `|α| - 2`, and `|α| - 1` when the relator is trivial.

## Main results

* `Alexander.McMullen.dvd_of_dvd_mul_kerHom`
* `Alexander.McMullen.exists_fibred_presentation`
* `Alexander.McMullen.exists_fibred_divisor`
-/

open LaurentPolynomial
open Matrix hiding mul_inv_rev zpow_add zpow_add_one zpow_sub_one

namespace Alexander.McMullen

section Evaluation

variable {H : Type*} [AddCommGroup H] (φ : H →+ ℤ)

/-- The inclusion of the group ring of the kernel of `φ`. -/
noncomputable def kerHom : AddMonoidAlgebra ℤ φ.ker →+* AddMonoidAlgebra ℤ H :=
  AddMonoidAlgebra.mapDomainRingHom ℤ φ.ker.subtype

/-- The inclusion of the group ring of the kernel on monomials. -/
theorem kerHom_single (k : φ.ker) (a : ℤ) :
    kerHom φ (AddMonoidAlgebra.single k a) = AddMonoidAlgebra.single (k : H) a :=
  (AddMonoidAlgebra.mapDomain_single ..)

/-- The inclusion of the group ring of the kernel is injective. -/
theorem kerHom_injective : Function.Injective (kerHom φ) :=
  AddMonoidAlgebra.mapDomain_injective Subtype.val_injective

/-- An element linear in a variable of degree one divides an element as soon as it divides a
nonzero multiple of it by an element free of that variable. -/
theorem dvd_of_dvd_mul_kerHom [IsDomain (AddMonoidAlgebra ℤ H)] {t : H} (ht : φ t = 1)
    (c x : AddMonoidAlgebra ℤ φ.ker) (hx : x ≠ 0) {z : AddMonoidAlgebra ℤ H}
    (h : AddMonoidAlgebra.single t 1 - kerHom φ c ∣ kerHom φ x * z) :
    AddMonoidAlgebra.single t 1 - kerHom φ c ∣ z := by
  set S : AddMonoidAlgebra ℤ H := AddMonoidAlgebra.single t 1 with hS
  have hSu : IsUnit S := .of_mul_eq_one (AddMonoidAlgebra.single (-t) 1) (by
    rw [hS, AddMonoidAlgebra.single_mul_single, add_neg_cancel, mul_one, AddMonoidAlgebra.one_def])
  rcases eq_or_ne c 0 with rfl | hc
  · rw [map_zero, sub_zero]
    exact hSu.dvd
  have : IsDomain (AddMonoidAlgebra ℤ φ.ker) := (kerHom_injective φ).isDomain
  let K := FractionRing (AddMonoidAlgebra ℤ φ.ker)
  let al := algebraMap (AddMonoidAlgebra ℤ φ.ker) K
  have hal : Function.Injective al := IsFractionRing.injective _ K
  let cu : Kˣ := Units.mk0 (al c) ((map_ne_zero_iff al hal).2 hc)
  let q : H →+ φ.ker := (AddMonoidHom.id H - (zmultiplesHom H t).comp φ).codRestrict φ.ker
    fun h => by simp [ht]
  let evMon : Multiplicative H →* K :=
    { toFun := fun h => al (AddMonoidAlgebra.single (q h.toAdd) 1) * (cu ^ φ h.toAdd : Kˣ)
      map_one' := by simp [← AddMonoidAlgebra.one_def]
      map_mul' := fun a b => by
        rw [toAdd_mul, map_add, map_add, zpow_add, Units.val_mul, mul_mul_mul_comm,
          ← map_mul, AddMonoidAlgebra.single_mul_single, mul_one] }
  let ev : AddMonoidAlgebra ℤ H →+* K := (AddMonoidAlgebra.lift ℤ K H evMon).toRingHom
  have hev : ∀ (g : H) (a : ℤ), ev (AddMonoidAlgebra.single g a) =
      a • (al (AddMonoidAlgebra.single (q g) 1) * (cu ^ φ g : Kˣ)) := fun g a =>
    (AddMonoidAlgebra.lift_single evMon g a).trans (by
      rw [Algebra.smul_def, zsmul_eq_mul, eq_intCast]
      rfl)
  have hevk : ∀ y, ev (kerHom φ y) = al y := fun y => by
    induction y using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => rw [map_add, map_add, ha, hb, map_add]
    | single k a =>
      have hk : φ (k : H) = 0 := k.2
      have hqk : q (k : H) = k := Subtype.ext (by simp [q, hk])
      rw [kerHom_single, hev, hk, hqk, zpow_zero, Units.val_one, mul_one, ← map_zsmul,
        AddMonoidAlgebra.smul_single, zsmul_one, Int.cast_id]
  have hevS : ev S = al c := by
    have hq0 : q t = 0 := Subtype.ext (by simp [q, ht])
    rw [hS, hev, ht, hq0, one_zsmul, zpow_one, ← AddMonoidAlgebra.one_def, map_one, one_mul]
    rfl
  have hred : ∀ z : AddMonoidAlgebra ℤ H, ∃ (N : ℕ) (z₀ : AddMonoidAlgebra ℤ φ.ker),
      S - kerHom φ c ∣ S ^ N * z - kerHom φ z₀ := by
    intro z
    induction z using AddMonoidAlgebra.induction_linear with
    | zero => exact ⟨0, 0, by simp⟩
    | add a b ha hb =>
      obtain ⟨N, a₀, ha⟩ := ha
      obtain ⟨M, b₀, hb⟩ := hb
      refine ⟨N + M, c ^ M * a₀ + c ^ N * b₀, ?_⟩
      have h1 : ∀ i, S - kerHom φ c ∣ S ^ i - kerHom φ c ^ i := fun i =>
        sub_dvd_pow_sub_pow _ _ i
      have h2 := ((ha.mul_left (S ^ M)).add ((h1 M).mul_right (kerHom φ a₀))).add
        ((hb.mul_left (S ^ N)).add ((h1 N).mul_right (kerHom φ b₀)))
      rw [map_add, map_mul, map_mul, map_pow, map_pow]
      refine h2.trans (dvd_of_eq ?_)
      ring
    | single g a =>
      refine ⟨(-φ g).toNat, AddMonoidAlgebra.single (q g) a *
        c ^ (φ g + (-φ g).toNat).toNat, ?_⟩
      have he : S ^ (-φ g).toNat * AddMonoidAlgebra.single g a =
          kerHom φ (AddMonoidAlgebra.single (q g) a) * S ^ (φ g + (-φ g).toNat).toNat := by
        have hnat : ((φ g + (-φ g).toNat).toNat : ℤ) = φ g + (-φ g).toNat :=
          Int.toNat_of_nonneg (by omega)
        rw [kerHom_single, hS, AddMonoidAlgebra.single_pow, AddMonoidAlgebra.single_pow, one_pow,
          one_pow, AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single,
          one_mul, mul_one]
        congr 1
        rw [← natCast_zsmul t ((φ g + (-φ g).toNat).toNat), hnat, add_zsmul, natCast_zsmul]
        simp [q]
        abel
      rw [he, map_mul, map_pow, ← mul_sub]
      exact (sub_dvd_pow_sub_pow _ _ _).mul_left _
  have hp0 : ev (S - kerHom φ c) = 0 := by rw [map_sub, hevS, hevk, sub_self]
  have hz : ev z = 0 := by
    obtain ⟨e, he⟩ := h
    have h1 := congrArg ev he
    rw [map_mul, map_mul, hevk, hp0, zero_mul] at h1
    exact (mul_eq_zero.1 h1).resolve_left ((map_ne_zero_iff al hal).2 hx)
  obtain ⟨N, z₀, hz₀⟩ := hred z
  have h0 : z₀ = 0 := hal (by
    obtain ⟨e, he⟩ := hz₀
    have h1 := congrArg ev he
    rw [map_mul, hp0, zero_mul, map_sub, map_mul, hz, mul_zero, zero_sub, neg_eq_zero, hevk] at h1
    rw [h1, map_zero])
  rw [h0, map_zero, sub_zero] at hz₀
  exact (hSu.pow N).dvd_mul_left.1 hz₀

end Evaluation

section Free

variable {α : Type*} [Fintype α] [DecidableEq α] {K : Type*} [AddCommGroup K]

/-- A crossed homomorphism of a free group is the free differential applied to its values on the
generators. -/
theorem eq_sum_multiRow_smul (χ : FreeGroup α →* Multiplicative K) {Λ : Type*} [Ring Λ]
    (e : AddMonoidAlgebra ℤ K →+* Λ) {V : Type*} [AddCommGroup V] [_root_.Module Λ V]
    (d : FreeGroup α → V)
    (hd : ∀ u v, d (u * v) = d u + e (AddMonoidAlgebra.single (χ u).toAdd 1) • d v)
    (w : FreeGroup α) : d w = ∑ a, e (multiRow χ w a) • d (FreeGroup.of a) := by
  have h1 : d 1 = 0 := by
    have h := hd 1 1
    rwa [mul_one, map_one, toAdd_one, ← AddMonoidAlgebra.one_def, map_one, one_smul,
      right_eq_add] at h
  induction w using FreeGroup.induction_on with
  | C1 => simp [h1, multiRow_one]
  | of a =>
    rw [multiRow_of, Finset.sum_eq_single a (fun b _ hb => by simp [Pi.single_eq_of_ne hb])
      (fun hb => absurd (Finset.mem_univ a) hb), Pi.single_eq_same, map_one, one_smul]
  | inv_of a ih =>
    have h := hd (FreeGroup.of a)⁻¹ (FreeGroup.of a)
    rw [inv_mul_cancel, h1] at h
    rw [eq_neg_of_add_eq_zero_left h.symm, multiRow_inv, multiRow_of,
      Finset.sum_eq_single a (fun b _ hb => by simp [Pi.single_eq_of_ne hb])
        (fun hb => absurd (Finset.mem_univ a) hb)]
    simp [neg_smul]
  | mul u v hu hv =>
    rw [hd, hu, hv, multiRow_mul, Finset.smul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => by
      simp [add_smul, mul_smul]

/-- The free differential of the image of a word under an endomorphism over `χ` is its free
differential times the matrix of those of the images of the generators. -/
theorem multiRow_lift (χ : FreeGroup α →* Multiplicative K) (θ : α → FreeGroup α)
    (hθ : ∀ a, χ (θ a) = χ (FreeGroup.of a)) (w : FreeGroup α) :
    multiRow χ (FreeGroup.lift θ w) = multiRow χ w ᵥ* Matrix.of (fun a => multiRow χ (θ a)) := by
  have hχ : χ.comp (FreeGroup.lift θ) = χ := FreeGroup.ext_hom _ _ fun a => by simp [hθ]
  rw [eq_sum_multiRow_smul χ (RingHom.id _) (fun v => multiRow χ (FreeGroup.lift θ v))
    (fun u v => by
      rw [map_mul, multiRow_mul, ← MonoidHom.comp_apply χ, hχ]
      rfl) w]
  funext b
  simp [vecMul, dotProduct]

end Free

variable {H : Type} [AddCommGroup H] (φ : H →+ ℤ) {α : Type} [Fintype α] [DecidableEq α]

/-- The bordered matrix of a fibred class: `T - P` bordered by the column of the `1 - χ a` and the
row `v`. -/
noncomputable def fibredMatrix (t : H) (χ : FreeGroup α →* Multiplicative φ.ker)
    (θ : α → FreeGroup α) (R : FreeGroup α) :
    Matrix (α ⊕ Unit) (α ⊕ Unit) (AddMonoidAlgebra ℤ H) :=
  fromBlocks
    (Matrix.scalar α (AddMonoidAlgebra.single t 1) -
      Matrix.of fun a b => kerHom φ (multiRow χ (θ a) b))
    (Matrix.of fun a _ => kerHom φ (1 - AddMonoidAlgebra.single (χ (FreeGroup.of a)).toAdd 1))
    (Matrix.of fun _ b => kerHom φ (multiRow χ R b)) 0

section Presentation

variable {G : Type} [Group G] {pr : G →* Multiplicative H} {ψ : G →* Multiplicative ℤ}
  {A : Type*} [AddCommGroup A] [_root_.Module (AddMonoidAlgebra ℤ H) A] {c : G → A}

/-- **The presentation of a fibred class.**  If the kernel of `ψ` has generators `α` and the
single relator `R`, the bordered matrix presents the universal target of crossed homomorphisms
over `pr`. -/
theorem exists_fibred_presentation
    (hc : ∀ g h, c (g * h) = c g + AddMonoidAlgebra.single (pr g).toAdd (1 : ℤ) • c h)
    (hspan : Submodule.span (AddMonoidAlgebra ℤ H) (Set.range c) = ⊤)
    (huniv : ∀ (M : Type) [AddCommGroup M] [_root_.Module (AddMonoidAlgebra ℤ H) M] (f : G → M),
      (∀ g h, f (g * h) = f g + AddMonoidAlgebra.single (pr g).toAdd (1 : ℤ) • f h) →
      ∃ L : A →ₗ[AddMonoidAlgebra ℤ H] M, ∀ g, L (c g) = f g)
    {m : G} (hm : ψ m = Multiplicative.ofAdd 1) (f : FreeGroup α →* G) (hrange : f.range = ψ.ker)
    {R : FreeGroup α} (hkerf : f.ker = Subgroup.normalClosure {R})
    (χ : FreeGroup α →* Multiplicative φ.ker)
    (hχ : ∀ w, ((χ w).toAdd : H) = (pr (f w)).toAdd)
    (θ : α → FreeGroup α) (hθ : ∀ a, f (θ a) = m * f (FreeGroup.of a) * m⁻¹) :
    ∃ p : (α ⊕ Unit → AddMonoidAlgebra ℤ H) →ₗ[AddMonoidAlgebra ℤ H] A, Function.Surjective p ∧
      LinearMap.ker p = Submodule.span (AddMonoidAlgebra ℤ H)
        (Set.range (fibredMatrix φ (pr m).toAdd χ θ R)) := by
  classical
  set Λ := AddMonoidAlgebra ℤ H
  set F := fibredMatrix φ (pr m).toAdd χ θ R with hF
  let gen : α ⊕ Unit → G := Sum.elim (fun a => f (FreeGroup.of a)) fun _ => m
  let p : (α ⊕ Unit → Λ) →ₗ[Λ] A := Fintype.linearCombination Λ fun j => c (gen j)
  have hpr : ∀ w, kerHom φ (AddMonoidAlgebra.single (χ w).toAdd 1) =
      AddMonoidAlgebra.single (pr (f w)).toAdd 1 := fun w => by rw [kerHom_single, hχ]
  have hcf : ∀ w, c (f w) = ∑ a, kerHom φ (multiRow χ w a) • c (f (FreeGroup.of a)) :=
    eq_sum_multiRow_smul χ (kerHom φ) (fun w => c (f w)) fun u v => by rw [map_mul, hc, hpr]
  have hc1 : c 1 = 0 := by
    have h := hc 1 1
    rwa [mul_one, map_one, toAdd_one, ← AddMonoidAlgebra.one_def, one_smul, right_eq_add] at h
  have hfR : f R = 1 := MonoidHom.mem_ker.1 (hkerf ▸ Subgroup.subset_normalClosure rfl)
  -- generation
  have hfk : ∀ w, f w ∈ ψ.ker := fun w => hrange.le ⟨w, rfl⟩
  have hsplit : ∀ g, ∃ w, g = f w * m ^ (ψ g).toAdd := fun g => by
    obtain ⟨w, hw⟩ := hrange.ge (show g * m ^ (-(ψ g).toAdd) ∈ ψ.ker from
      MonoidHom.mem_ker.2 (Alexander.map_mul_zpow_neg_eq_one ψ m hm g))
    exact ⟨w, by rw [hw, mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero, mul_one]⟩
  have hgen : ∀ g, c g ∈ LinearMap.range p := by
    let Q : Subgroup G :=
      { carrier := {g | c g ∈ LinearMap.range p}
        one_mem' := by
          change c 1 ∈ LinearMap.range p
          rw [hc1]
          exact zero_mem _
        mul_mem' := fun {a b} ha hb => by
          change c (a * b) ∈ LinearMap.range p
          rw [hc]
          exact add_mem ha (Submodule.smul_mem _ _ hb)
        inv_mem' := fun {a} ha => by
          change c a⁻¹ ∈ LinearMap.range p
          have h := hc a⁻¹ a
          rw [inv_mul_cancel, hc1] at h
          rw [eq_neg_of_add_eq_zero_left h.symm]
          exact neg_mem (Submodule.smul_mem _ _ ha) }
    have hQ : ∀ j, gen j ∈ Q := fun j => ⟨Pi.single j 1, by simp [p]⟩
    intro g
    obtain ⟨w, hw⟩ := hsplit g
    rw [hw]
    refine Q.mul_mem ?_ (Q.zpow_mem (hQ (Sum.inr ())) _)
    change c (f w) ∈ LinearMap.range p
    rw [hcf]
    exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (hQ (Sum.inl a))
  refine ⟨p, fun a => ?_, le_antisymm ?_ (Submodule.span_le.2 ?_)⟩
  · exact (show ⊤ ≤ LinearMap.range p from hspan.ge.trans (Submodule.span_le.2
      (Set.range_subset_iff.2 hgen))) (Submodule.mem_top (x := a))
  swap
  · -- the rows are relations
    rintro _ ⟨i, rfl⟩
    change p (F i) = 0
    rcases i with a | u
    · have h := congrArg c (hθ a)
      rw [hcf, hc, hc] at h
      have hinv := hc m m⁻¹
      rw [mul_inv_cancel, hc1] at hinv
      have hconj : (pr (m * f (FreeGroup.of a))).toAdd =
          (pr (f (FreeGroup.of a))).toAdd + (pr m).toAdd := by
        rw [map_mul, toAdd_mul, add_comm]
      rw [hconj, ← one_mul (1 : ℤ), ← AddMonoidAlgebra.single_mul_single, mul_smul, one_mul,
        eq_neg_of_add_eq_zero_right hinv.symm] at h
      simp only [p, F, fibredMatrix, Fintype.linearCombination_apply, Fintype.sum_sum_type,
        fromBlocks_apply₁₁, fromBlocks_apply₁₂, Matrix.sub_apply, Matrix.of_apply, gen,
        Sum.elim_inl, Sum.elim_inr, sub_smul, Finset.sum_sub_distrib]
      rw [Finset.sum_eq_single a (fun b _ hb => by simp [Ne.symm hb])
        (fun hb => absurd (Finset.mem_univ a) hb), h]
      simp [hpr, sub_smul]
      abel
    · simp only [p, F, fibredMatrix, Fintype.linearCombination_apply, Fintype.sum_sum_type,
        fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.of_apply, gen,
        Sum.elim_inl, Sum.elim_inr, Matrix.zero_apply, zero_smul, Finset.sum_const_zero, add_zero]
      rw [← hcf, hfR, hc1]
  · -- the universal property of the cokernel
    intro x hx
    set N := Submodule.span Λ (Set.range F) with hN
    let bas : α ⊕ Unit → (α ⊕ Unit → Λ) ⧸ N := fun j => N.mkQ (Pi.single j 1)
    let W : Type := Multiplicative ((α ⊕ Unit → Λ) ⧸ N) ⋊[singleAut H ((α ⊕ Unit → Λ) ⧸ N)]
      Multiplicative H
    let Ψ₀ : FreeGroup α →* W := FreeGroup.lift fun a =>
      ⟨Multiplicative.ofAdd (bas (Sum.inl a)), pr (f (FreeGroup.of a))⟩
    have hright : ∀ w, (Ψ₀ w).right = pr (f w) := fun w => DFunLike.congr_fun
      (FreeGroup.ext_hom (SemidirectProduct.rightHom.comp Ψ₀) (pr.comp f) fun a => by simp [Ψ₀]) w
    have hleft : ∀ w, (Ψ₀ w).left.toAdd =
        ∑ a, kerHom φ (multiRow χ w a) • bas (Sum.inl a) := fun w => by
      have := eq_sum_multiRow_smul χ (kerHom φ) (fun w => (Ψ₀ w).left.toAdd) (fun u v => by
        rw [map_mul, SemidirectProduct.mul_left, singleAut_apply, hright, hpr]
        rfl) w
      simpa [Ψ₀] using this
    have hrow : ∀ i, ∑ j, F i j • bas j = 0 := fun i => by
      simp only [bas, ← map_smul, ← map_sum]
      rw [← pi_eq_sum_univ' (F i)]
      exact (Submodule.Quotient.mk_eq_zero N).2 (Submodule.subset_span ⟨i, rfl⟩)
    have hR0 : Ψ₀ R = 1 := by
      refine SemidirectProduct.ext (Multiplicative.toAdd.injective ?_) 
        (by rw [hright, hfR, map_one]; rfl)
      rw [hleft]
      have := hrow (Sum.inr ())
      simpa [F, fibredMatrix, Fintype.sum_sum_type] using this
    let f' : FreeGroup α →* ψ.ker := f.codRestrict ψ.ker hfk
    have hf' : Function.Surjective f' := fun k => by
      obtain ⟨w, hw⟩ := hrange.ge k.2
      exact ⟨w, Subtype.ext hw⟩
    have hle : f'.ker ≤ Ψ₀.ker := by
      intro w hw
      have hw' : w ∈ f.ker := congrArg Subtype.val (MonoidHom.mem_ker.1 hw)
      rw [hkerf] at hw'
      exact Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.2 hR0) hw'
    let Ψ₁ : ψ.ker →* W := f'.liftOfSurjective hf' ⟨Ψ₀, hle⟩
    have hΨ₁ : ∀ w, Ψ₁ (f' w) = Ψ₀ w := fun w =>
      f'.liftOfRightInverse_comp_apply _ _ ⟨Ψ₀, hle⟩ w
    let Y : W := ⟨Multiplicative.ofAdd (bas (Sum.inr ())), pr m⟩
    let conj : MulAut ψ.ker := MulAut.conjNormal m
    have hconj : ∀ k, Ψ₁ (conj k) = Y * Ψ₁ k * Y⁻¹ := by
      suffices Ψ₁.comp conj.toMonoidHom = (MulAut.conj Y).toMonoidHom.comp Ψ₁ from
        fun k => DFunLike.congr_fun this k
      refine (MonoidHom.cancel_right hf').1 (FreeGroup.ext_hom _ _ fun a => ?_)
      show Ψ₁ (conj (f' (FreeGroup.of a))) = Y * Ψ₁ (f' (FreeGroup.of a)) * Y⁻¹
      have e : conj (f' (FreeGroup.of a)) = f' (θ a) := Subtype.ext (hθ a).symm
      rw [e, hΨ₁, hΨ₁]
      refine eq_mul_inv_of_mul_eq (SemidirectProduct.ext (Multiplicative.toAdd.injective ?_) ?_)
      · rw [SemidirectProduct.mul_left, SemidirectProduct.mul_left, singleAut_apply,
          singleAut_apply, toAdd_mul, toAdd_mul, toAdd_ofAdd, toAdd_ofAdd, hleft, hright]
        have := hrow (Sum.inl a)
        simp only [F, fibredMatrix, Fintype.sum_sum_type, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
          Matrix.sub_apply, Matrix.of_apply, sub_smul, Finset.sum_sub_distrib] at this
        rw [Finset.sum_eq_single a (fun b _ hb => by simp [Ne.symm hb])
          (fun hb => absurd (Finset.mem_univ a) hb)] at this
        simp [hpr, sub_smul] at this
        rw [hθ a, map_mul pr, map_mul pr, map_inv pr, mul_comm (pr m), mul_inv_cancel_right]
        simp only [Y, Ψ₀, FreeGroup.lift_apply_of, toAdd_ofAdd]
        rw [eq_comm, ← sub_eq_zero, ← this]
        abel
      · rw [SemidirectProduct.mul_right, SemidirectProduct.mul_right, hright, hright, hθ,
          map_mul pr, map_mul pr, map_inv pr, inv_mul_cancel_right]
    have hconjz : ∀ (i : ℤ) k, Ψ₁ ((conj ^ i) k) = Y ^ i * Ψ₁ k * (Y ^ i)⁻¹ := fun i => by
      induction i using Int.induction_on with
      | zero => simp
      | succ i ih =>
        intro k
        rw [zpow_add_one, MulAut.mul_apply, ih, hconj, zpow_add_one]
        simp only [mul_inv_rev, mul_assoc]
      | pred i ih =>
        intro k
        obtain ⟨k, rfl⟩ := conj.surjective k
        rw [zpow_sub_one, MulAut.mul_apply, MulAut.inv_apply_self, ih, hconj, zpow_sub_one]
        simp [mul_assoc]
    let kp : G → ψ.ker := fun g => ⟨g * m ^ (-(ψ g).toAdd),
      MonoidHom.mem_ker.2 (Alexander.map_mul_zpow_neg_eq_one ψ m hm g)⟩
    let Ψ : G →* W := MonoidHom.mk' (fun g => Ψ₁ (kp g) * Y ^ (ψ g).toAdd) fun g h => by
      have e : kp (g * h) = kp g * (conj ^ (ψ g).toAdd) (kp h) := Subtype.ext (by
        rw [← map_zpow MulAut.conjNormal]
        simp only [kp, Subgroup.coe_mul, MulAut.conjNormal_apply, map_mul, toAdd_mul, neg_add_rev,
          zpow_add]
        group)
      rw [e, map_mul, hconjz, map_mul, toAdd_mul, zpow_add]
      simp only [mul_assoc, inv_mul_cancel_left]
    have hΨr : ∀ g, (Ψ g).right = pr g := fun g => by
      obtain ⟨w, hw⟩ := hf' (kp g)
      have hg : f w * m ^ (ψ g).toAdd = g := by
        rw [show f w = kp g from congrArg Subtype.val hw]
        simp [kp]
      show (Ψ₁ (kp g) * Y ^ (ψ g).toAdd).right = pr g
      rw [SemidirectProduct.mul_right, ← hw, hΨ₁, hright]
      conv_rhs => rw [← hg, map_mul, map_zpow]
      exact congrArg _ (map_zpow SemidirectProduct.rightHom Y _)
    obtain ⟨L, hL⟩ := huniv ((α ⊕ Unit → Λ) ⧸ N) (fun g => (Ψ g).left.toAdd) fun g h => by
      rw [map_mul, SemidirectProduct.mul_left, singleAut_apply, hΨr]
      rfl
    have hbas : ∀ j, L (c (gen j)) = bas j := fun j => by
      rw [hL]
      rcases j with a | ⟨⟩
      · have hk0 : ψ (f (FreeGroup.of a)) = 1 := MonoidHom.mem_ker.1 (hfk _)
        have e : kp (f (FreeGroup.of a)) = f' (FreeGroup.of a) :=
          Subtype.ext (by simp [kp, hk0]; rfl)
        show (Ψ₁ (kp (f (FreeGroup.of a))) * Y ^ (ψ (f (FreeGroup.of a))).toAdd).left.toAdd = _
        rw [e, hΨ₁, hk0, toAdd_one, zpow_zero, mul_one]
        simp [Ψ₀]
      · have e : kp m = 1 := Subtype.ext (by simp [kp, hm])
        show (Ψ₁ (kp m) * Y ^ (ψ m).toAdd).left.toAdd = _
        rw [e, map_one, one_mul, hm, toAdd_ofAdd, zpow_one]
        rfl
    have hmk : L.comp p = N.mkQ := LinearMap.pi_ext' fun j => LinearMap.ext_ring (by
      show L (p (Pi.single j 1)) = bas j
      simp [p, hbas])
    have := LinearMap.congr_fun hmk x
    rw [LinearMap.comp_apply, LinearMap.mem_ker.1 hx, map_zero] at this
    exact (Submodule.Quotient.mk_eq_zero N).1 this.symm

end Presentation

/-- **A divisor of the first elementary ideal.**  When `χ` is not trivial on the generators, the
conjugation is invertible up to the relator and the relator has exponent sums zero, the maximal
proper minors of the bordered matrix have a common divisor whose specialisation has breadth at
least `|α| - 2`, and `|α| - 1` if the relator is trivial. -/
theorem exists_fibred_divisor [IsDomain (AddMonoidAlgebra ℤ H)] {t : H} (ht : φ t = 1)
    (χ : FreeGroup α →* Multiplicative φ.ker) (θ θ' : α → FreeGroup α) (R : FreeGroup α)
    (hne : ∃ a, χ (FreeGroup.of a) ≠ 1)
    (hθ : ∀ a, χ (θ a) = χ (FreeGroup.of a)) (hθ' : ∀ a, χ (θ' a) = χ (FreeGroup.of a))
    (hR : χ R = 1) (hθR : FreeGroup.lift θ R ∈ Subgroup.normalClosure {R})
    (hinv : ∀ a, (FreeGroup.of a)⁻¹ * FreeGroup.lift θ' (θ a) ∈ Subgroup.normalClosure {R})
    (hexp : ∀ b, AddMonoidAlgebra.mapDomainRingHom ℤ (0 : φ.ker →+ Unit) (multiRow χ R b) = 0) :
    (∃ x ∈ (fibredMatrix φ t χ θ R).elementaryIdeal 1, specialize φ x ≠ 0) ∧
      ∃ (δ : AddMonoidAlgebra ℤ H) (d : ℕ),
        (fibredMatrix φ t χ θ R).elementaryIdeal 1 ≤ Ideal.span {δ} ∧
        breadth (specialize φ δ) = (d : WithBot ℕ) ∧ Fintype.card α ≤ d + 2 ∧
        (R = 1 → Fintype.card α ≤ d + 1) := by
  classical
  set ι₀ := kerHom φ
  set S : AddMonoidAlgebra ℤ H := AddMonoidAlgebra.single t 1 with hS
  set F := fibredMatrix φ t χ θ R with hF
  set P : Matrix α α (AddMonoidAlgebra ℤ φ.ker) := Matrix.of fun a => multiRow χ (θ a) with hP
  set M : Matrix α α (AddMonoidAlgebra ℤ H) := Matrix.scalar α S - P.map ι₀ with hM
  set v := multiRow χ R with hv
  set w : α → AddMonoidAlgebra ℤ φ.ker := fun a =>
    AddMonoidAlgebra.single (χ (FreeGroup.of a)).toAdd 1 - 1 with hw
  have hFM : F = fromBlocks M (Matrix.of fun a _ => ι₀ (-w a))
      (Matrix.of fun _ b => ι₀ (v b)) 0 := by
    rw [hF, fibredMatrix]
    congr 1
    ext a u
    simp [hw, ι₀]
  -- the class of the conjugated relator
  obtain ⟨c, hc⟩ : ∃ c, v ᵥ* P = c • v := by
    have h := multiRow_sub_mem χ (Submodule.span _ {v}) (fun _ : Unit => R) (fun _ => hR)
      (fun _ => Submodule.subset_span rfl) (w := 1) (w' := FreeGroup.lift θ R)
      (by rwa [inv_one, one_mul, Set.range_const])
    rw [multiRow_one, sub_zero, multiRow_lift χ θ hθ] at h
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 h
    exact ⟨c, hc.symm⟩
  -- the null vectors
  set u : α ⊕ Unit → AddMonoidAlgebra ℤ H := Sum.elim (fun a => ι₀ (w a)) fun _ => S - 1
  have hu : F *ᵥ u = 0 := by
    funext i
    rcases i with a | ⟨⟩
    · have h := congrArg ι₀ (sum_multiRow_mul χ (θ a))
      rw [hθ a, map_sum] at h
      simp only [mulVec, dotProduct, hFM, Fintype.sum_sum_type, fromBlocks_apply₁₁,
        fromBlocks_apply₁₂, u, Sum.elim_inl, Sum.elim_inr, hM, Matrix.sub_apply, Matrix.map_apply,
        sub_mul, Finset.sum_sub_distrib, hP, Matrix.of_apply, Pi.zero_apply, ← map_mul, hw, h]
      rw [Finset.sum_eq_single a (fun b _ hb => by simp [Ne.symm hb])
        (fun hb => absurd (Finset.mem_univ a) hb)]
      simp
      ring
    · have h := congrArg ι₀ (sum_multiRow_mul χ R)
      rw [hR, map_sum] at h
      simp only [mulVec, dotProduct, hFM, Fintype.sum_sum_type, fromBlocks_apply₂₁,
        fromBlocks_apply₂₂, u, Sum.elim_inl, Sum.elim_inr, Matrix.of_apply, Pi.zero_apply,
        ← map_mul, hw, hv, h]
      simp [← AddMonoidAlgebra.one_def]
  set y : α ⊕ Unit → AddMonoidAlgebra ℤ H :=
    if v = 0 then Pi.single (Sum.inr ()) 1 else Sum.elim (fun a => ι₀ (v a)) fun _ => -(S - ι₀ c)
  have hy : y ᵥ* F = 0 := by
    by_cases hv0 : v = 0
    · simp only [y, if_pos hv0]
      funext j
      rw [single_one_vecMul]
      rcases j with b | ⟨⟩ <;> simp [hFM, hv0]
    · simp only [y, if_neg hv0]
      funext j
      rcases j with b | ⟨⟩
      · have h := congrArg ι₀ (congrFun hc b)
        simp only [vecMul, dotProduct, map_sum, map_mul, Pi.smul_apply, smul_eq_mul] at h
        simp only [vecMul, dotProduct, hFM, Fintype.sum_sum_type, fromBlocks_apply₁₁,
          fromBlocks_apply₂₁, Sum.elim_inl, Sum.elim_inr, hM, Matrix.sub_apply, Matrix.map_apply,
          mul_sub, Finset.sum_sub_distrib, Matrix.of_apply, Pi.zero_apply, h]
        rw [Finset.sum_eq_single b (fun a _ ha => by simp [ha])
          (fun hb => absurd (Finset.mem_univ b) hb)]
        simp
        ring
      · have h := congrArg ι₀ (sum_multiRow_mul χ R)
        rw [hR, map_sum] at h
        simp only [vecMul, dotProduct, hFM, Fintype.sum_sum_type, fromBlocks_apply₁₂,
          fromBlocks_apply₂₂, Sum.elim_inl, Sum.elim_inr, Matrix.of_apply, Pi.zero_apply, map_neg,
          mul_neg, Finset.sum_neg_distrib, ← map_mul, hw, hv, h]
        simp [← AddMonoidAlgebra.one_def]
  -- the two divisors
  have hS1 : specialize φ S = T 1 := by
    rw [hS, specialize_single, ht, Int.cast_one, map_one, one_mul]
  have hk : ∀ z, specialize φ (ι₀ z) =
      C ((AddMonoidAlgebra.mapDomainRingHom ℤ (0 : φ.ker →+ Unit) z).coeff () : ℚ) := fun z => by
    induction z using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb =>
      rw [map_add, map_add, ha, hb]
      simp [AddMonoidAlgebra.coeff_add, Finsupp.mapDomain_add]
    | single k a =>
      rw [kerHom_single, specialize_single, show φ (k : H) = 0 from k.2, T_zero, mul_one,
        AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain_single]
      simp
  have hlin : ∀ a : ℚ, (T 1 - C a : ℚ[T;T⁻¹]) ≠ 0 ∧
      ∃ d : ℕ, breadth (T 1 - C a : ℚ[T;T⁻¹]) = (d : WithBot ℕ) ∧ d ≤ 1 := fun a => by
    have e : (T 1 - C a : ℚ[T;T⁻¹]) = Polynomial.toLaurent (Polynomial.X - Polynomial.C a) := by
      rw [map_sub, Polynomial.toLaurent_X, Polynomial.toLaurent_C]
    have hX := Polynomial.X_sub_C_ne_zero a
    have h0 : Polynomial.toLaurent (Polynomial.X - Polynomial.C a) ≠ 0 := fun h =>
      hX (Polynomial.toLaurent_injective (h.trans (map_zero _).symm))
    obtain ⟨r, s, -, -, -, -, hb⟩ := exists_extremes_breadth h0
    have hle := breadth_toLaurent_le_natDegree hX
    rw [Polynomial.natDegree_X_sub_C, hb] at hle
    rw [e]
    exact ⟨h0, _, hb, by exact_mod_cast hle⟩
  have hul : u (Sum.inr ()) ≠ 0 := fun h => (hlin 1).1 (by
    simpa [u, hS1] using congrArg (specialize φ) h)
  have hyl : y (Sum.inr ()) ≠ 0 := fun h => by
    by_cases hv0 : v = 0
    · simp [y, hv0] at h
    · have h1 := congrArg (specialize φ) h
      simp only [y, if_neg hv0, Sum.elim_inr, map_neg, map_sub, hS1, hk, map_zero, neg_eq_zero]
        at h1
      exact (hlin _).1 h1
  obtain ⟨a₀, ha₀⟩ := hne
  have hw0 : w a₀ ≠ 0 := fun h => ha₀ (Multiplicative.toAdd.injective (by
    have h1 := congrArg AddMonoidAlgebra.coeff (sub_eq_zero.1 h)
    rw [AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single]
      at h1
    exact (Finsupp.single_left_inj one_ne_zero).1 h1))
  have : IsDomain (AddMonoidAlgebra ℤ φ.ker) := (kerHom_injective φ).isDomain
  -- a nonzero product free of the variable
  obtain ⟨k₀, z₀, hz₀, hk₀⟩ : ∃ k z₀, z₀ ≠ 0 ∧ u (Sum.inl a₀) * y k = ι₀ z₀ := by
    by_cases hv0 : v = 0
    · exact ⟨Sum.inr (), w a₀, hw0, by simp [u, y, hv0]⟩
    · obtain ⟨b, hb⟩ := Function.ne_iff.1 hv0
      exact ⟨Sum.inl b, w a₀ * v b, mul_ne_zero hw0 hb, by simp [u, y, hv0]⟩
  obtain ⟨δ, hδ, hminor⟩ := exists_dvd_all_minors hu hy hul hyl
    (fun z hz => by
      have h := hz (Sum.inl a₀) k₀
      rw [hk₀] at h
      simp only [u, Sum.elim_inr] at h ⊢
      rw [← map_one ι₀] at h ⊢
      exact dvd_of_dvd_mul_kerHom φ ht 1 z₀ hz₀ h)
    (fun z hz => by
      have h := hz (Sum.inl a₀) k₀
      rw [hk₀] at h
      by_cases hv0 : v = 0
      · simp [y, hv0]
      · simp only [y, if_neg hv0, Sum.elim_inr, neg_dvd] at h ⊢
        exact dvd_of_dvd_mul_kerHom φ ht c z₀ hz₀ h)
  -- the cofactor at the corner
  have hD : F.adjugate (Sum.inr ()) (Sum.inr ()) = M.det := by
    have e : F.updateRow (Sum.inr ()) (Pi.single (Sum.inr ()) 1) =
        fromBlocks M (Matrix.of fun a _ => ι₀ (-w a)) 0 1 := by
      rw [hFM]
      ext i j
      rcases i with a | ⟨⟩
      · rw [updateRow_ne (by simp)]
        rcases j with b | ⟨⟩ <;> rfl
      · rw [updateRow_self]
        rcases j with b | ⟨⟩ <;> simp
    rw [adjugate_apply, e, det_fromBlocks_zero₂₁, det_one, mul_one]
  -- its specialisation is a characteristic polynomial
  set P₀ : Matrix α α ℚ := P.map fun z =>
    ((AddMonoidAlgebra.mapDomainRingHom ℤ (0 : φ.ker →+ Unit) z).coeff () : ℚ) with hP₀
  have hMs : specialize φ M.det = Polynomial.toLaurent P₀.charpoly := by
    rw [RingHom.map_det, Matrix.charpoly, RingHom.map_det]
    congr 1
    ext a b
    simp [hM, hP₀, charmatrix_apply, hS1, hk, diagonal_apply, apply_ite (specialize φ),
      apply_ite Polynomial.toLaurent]
  have hdet : P₀.det ≠ 0 := by
    let ε : AddMonoidAlgebra ℤ φ.ker →+* AddMonoidAlgebra ℤ Unit :=
      AddMonoidAlgebra.mapDomainRingHom ℤ (0 : φ.ker →+ Unit)
    have hone : P.map ε * (Matrix.of fun a => multiRow χ (θ' a)).map ε = 1 := by
      rw [← Matrix.map_mul]
      refine Matrix.ext fun a b => ?_
      have h := multiRow_sub_mem χ (Submodule.span _ {v}) (fun _ : Unit => R) (fun _ => hR)
        (fun _ => Submodule.subset_span rfl) (w := FreeGroup.of a)
        (w' := FreeGroup.lift θ' (θ a)) (by rw [Set.range_const]; exact hinv a)
      rw [multiRow_lift χ θ' hθ', multiRow_of] at h
      obtain ⟨e, he⟩ := Submodule.mem_span_singleton.1 h
      have h1 := congrArg ε (congrFun he b)
      simp only [Pi.smul_apply, smul_eq_mul, map_mul, Pi.sub_apply, map_sub] at h1
      rw [show ε (v b) = 0 from hexp b, mul_zero, eq_comm, sub_eq_zero] at h1
      rw [Matrix.map_apply, show (P * Matrix.of fun a => multiRow χ (θ' a)) a b =
        ((P a) ᵥ* Matrix.of fun a => multiRow χ (θ' a)) b from rfl]
      refine h1.trans ?_
      rcases eq_or_ne a b with rfl | hab
      · simp
      · simp [hab, Ne.symm hab]
    let ev : AddMonoidAlgebra ℤ Unit →+* ℚ :=
      (AddMonoidAlgebra.lift ℤ ℚ Unit 1).toRingHom
    have hev : ∀ z : AddMonoidAlgebra ℤ Unit, ev z = (z.coeff () : ℚ) := fun z => by
      induction z using AddMonoidAlgebra.induction_linear with
      | zero => simp
      | add a b ha hb => rw [map_add, ha, hb]; simp [AddMonoidAlgebra.coeff_add]
      | single k a => simp [ev]
    have h2 := congrArg Matrix.det (congrArg (fun X => X.map ev) hone)
    rw [Matrix.map_mul, det_mul, Matrix.map_one ev (map_zero ev) (map_one ev), det_one] at h2
    have hPP : P₀ = (P.map ε).map ev := by ext; simp [hP₀, hev, ε]
    rw [hPP]
    exact left_ne_zero_of_mul_eq_one h2
  have hmon := P₀.charpoly_monic
  have hcp : breadth (Polynomial.toLaurent P₀.charpoly) = (Fintype.card α : WithBot ℕ) := by
    rw [← Matrix.charpoly_natDegree_eq_dim P₀]
    refine le_antisymm (breadth_toLaurent_le_natDegree hmon.ne_zero) (le_of_eq ?_)
    have hco : ∀ n : ℕ, (Polynomial.toLaurent P₀.charpoly).coeff (n : ℤ) = P₀.charpoly.coeff n :=
      fun n => by
        rw [coeff_toLaurent]
        exact Finsupp.mapDomain_apply Nat.cast_injective _ n
    rw [breadth_eq_of_extremes (r := 0) (s := (P₀.charpoly.natDegree : ℤ)) ?_ ?_ ?_]
    · simp
    · rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, hco]
      intro h0
      exact hdet (by rw [Matrix.det_eq_sign_charpoly_coeff, h0, mul_zero])
    · rw [hco]
      exact hmon.coeff_natDegree ▸ one_ne_zero
    · intro n hn
      rw [coeff_toLaurent] at hn
      by_cases h : n ∈ Set.range (Nat.cast : ℕ → ℤ)
      · obtain ⟨k, rfl⟩ := h
        replace hn : P₀.charpoly.coeff k ≠ 0 := by
          rwa [show ((k : ℕ) : ℤ) = Nat.castEmbedding k from rfl,
            Finsupp.mapDomain_apply Nat.castEmbedding.injective] at hn
        exact ⟨Int.natCast_nonneg k, by exact_mod_cast Polynomial.le_natDegree_of_ne_zero hn⟩
      · exact absurd (Finsupp.mapDomain_of_notMem_range _ _ h) hn
  have hdet0 : specialize φ M.det ≠ 0 := by
    rw [hMs]
    exact fun h => hmon.ne_zero (Polynomial.toLaurent_injective (h.trans (map_zero _).symm))
  have hcard : Fintype.card (α ⊕ Unit) = Fintype.card α + 1 := by simp
  refine ⟨⟨M.det, ?_, hdet0⟩, ?_⟩
  · let e := (finCongr (show Fintype.card (α ⊕ Unit) - 1 = Fintype.card α by simp)).trans
      (Fintype.equivFin α).symm
    refine Ideal.subset_span ⟨Sum.inl ∘ e, Sum.inl ∘ e, ?_⟩
    rw [show F.submatrix (Sum.inl ∘ e) (Sum.inl ∘ e) = M.submatrix e e by rw [hFM]; rfl,
      det_submatrix_equiv_self]
  -- the breadth of the divisor
  rw [hD] at hδ
  have hfac := congrArg (specialize φ) hδ
  rw [map_mul, map_mul, hMs] at hfac
  have hne3 : specialize φ (u (Sum.inr ())) * specialize φ (y (Sum.inr ())) * specialize φ δ ≠ 0 :=
    hfac ▸ (hMs ▸ hdet0)
  obtain ⟨r, s, -, -, -, -, hbd⟩ := exists_extremes_breadth (right_ne_zero_of_mul hne3)
  obtain ⟨d₁, hd₁, hd₁le⟩ := (hlin 1).2
  obtain ⟨d₂, hd₂, hd₂le, hd₂0⟩ : ∃ d₂ : ℕ, breadth (specialize φ (y (Sum.inr ()))) =
      (d₂ : WithBot ℕ) ∧ d₂ ≤ 1 ∧ (R = 1 → d₂ = 0) := by
    by_cases hv0 : v = 0
    · refine ⟨0, ?_, zero_le_one, fun _ => rfl⟩
      rw [show y (Sum.inr ()) = 1 by simp [y, hv0], map_one, breadth_one, Nat.cast_zero]
    · obtain ⟨d₂, hd₂, hle⟩ := (hlin _).2
      refine ⟨d₂, ?_, hle, fun h => absurd (by rw [hv, h, multiRow_one]) hv0⟩
      rw [← hd₂]
      simp only [y, if_neg hv0, Sum.elim_inr, map_neg, map_sub, hS1, hk]
      exact breadth_congr_of_associated (Associated.refl _).neg_left
  have hu1 : breadth (specialize φ (u (Sum.inr ()))) = (d₁ : WithBot ℕ) := by
    rw [← hd₁]
    simp [u, hS1]
  refine ⟨δ, (s - r).toNat, ?_, hbd, ?_⟩
  · refine Ideal.span_le.2 ?_
    rintro _ ⟨f, g, rfl⟩
    exact Ideal.mem_span_singleton.2 (hminor _ (by omega) f g)
  have hb := congrArg breadth hfac
  rw [hcp, breadth_mul (left_ne_zero_of_mul hne3) (right_ne_zero_of_mul hne3),
    breadth_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hne3))
      (right_ne_zero_of_mul (left_ne_zero_of_mul hne3)), hu1, hd₂, hbd, ← Nat.cast_add,
    ← Nat.cast_add] at hb
  have hb' : Fintype.card α = d₁ + d₂ + (s - r).toNat := WithBot.coe_injective hb
  refine ⟨by omega, fun h => ?_⟩
  have := hd₂0 h
  omega

end Alexander.McMullen
