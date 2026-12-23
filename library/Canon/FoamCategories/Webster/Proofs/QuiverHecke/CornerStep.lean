/-
Modules with nilpotent elements under induction from a corner.
-/
import Canon.FoamCategories.Webster.Proofs.QuiverHecke.NilpotentModules
import Canon.Lemmas.FloerLinks.Webster.CornerInduction
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The step along a corner

General facts about `HasNilpotentBound`: it passes along split surjections of algebras, it may be
checked after splitting by central idempotents or after killing central nilpotent elements, and a
module is reached from the module induced from the elements fixed by the image of a unit and from
modules killed by that image.

## Main results

* `FloerLinks.Webster.QuiverHecke.hasNilpotentBound_of_surjective`
* `FloerLinks.Webster.QuiverHecke.hasProjectiveDimensionLT_of_corner`
-/

noncomputable section

namespace FloerLinks.Webster.QuiverHecke

open CategoryTheory
open scoped TensorProduct

universe v w

variable {k : Type v} [Field k] {A B : Type w} [Ring A] [Algebra k A] [Ring B] [Algebra k B]
  {M : Type w} [AddCommGroup M] [Module A M] [Module k M] [IsScalarTower k A M]

/-- An element is nilpotent on a module when a power of it kills the module. -/
theorem isNilpotent_lsmul_iff {z : A} :
    IsNilpotent (Algebra.lsmul k k M z) ↔ ∃ e : ℕ, ∀ x : M, z ^ e • x = 0 := by
  refine exists_congr fun e => ?_
  rw [← map_pow]
  exact LinearMap.ext_iff

/-- Nilpotency passes to a submodule. -/
theorem isNilpotent_lsmul_of_injective {N : Type w} [AddCommGroup N] [Module A N] [Module k N]
    [IsScalarTower k A N] (f : N →ₗ[A] M) (hf : Function.Injective f) {z : A}
    (h : IsNilpotent (Algebra.lsmul k k M z)) : IsNilpotent (Algebra.lsmul k k N z) := by
  obtain ⟨e, he⟩ := isNilpotent_lsmul_iff.1 h
  exact isNilpotent_lsmul_iff.2 ⟨e, fun x => hf (by rw [map_smul, he, map_zero])⟩

/-- Nilpotency passes to a quotient. -/
theorem isNilpotent_lsmul_of_surjective {N : Type w} [AddCommGroup N] [Module A N] [Module k N]
    [IsScalarTower k A N] (f : M →ₗ[A] N) (hf : Function.Surjective f) {z : A}
    (h : IsNilpotent (Algebra.lsmul k k M z)) : IsNilpotent (Algebra.lsmul k k N z) := by
  obtain ⟨e, he⟩ := isNilpotent_lsmul_iff.1 h
  refine isNilpotent_lsmul_iff.2 ⟨e, fun x => ?_⟩
  obtain ⟨y, rfl⟩ := hf x
  rw [← map_smul, he, map_zero]

/-- A larger bound is a bound. -/
theorem HasNilpotentBound.mono {Z : Set A} {b c : ℕ} (h : HasNilpotentBound k A Z b)
    (hbc : b ≤ c) : HasNilpotentBound k A Z c :=
  fun M _ _ _ _ _ hM =>
    have := h M hM
    hasProjectiveDimensionLT_of_ge _ b c hbc

/-- A split surjection of algebras carries a bound to its target. -/
theorem hasNilpotentBound_of_surjective (f : A →ₐ[k] B) (hf : Function.Surjective f)
    (hsplit : HasRightSplitting (f : A →ₙₐ[k] B)) {Z : Set A} {Z' : Set B}
    (hZ : ∀ z ∈ Z, f z ∈ Z') {b : ℕ} (h : HasNilpotentBound k A Z (b + 1)) :
    HasNilpotentBound k B Z' (b + 1) := by
  intro M _ _ _ _ _ hM
  let : Module A M := Module.compHom M f.toRingHom
  have : IsScalarTower k A M := ⟨fun r a x => by
    show f (r • a) • x = r • f a • x
    rw [map_smul, smul_assoc]⟩
  have hA : HasProjectiveDimensionLT (ModuleCat.of A M) (b + 1) := h M fun z hz => by
    obtain ⟨e, he⟩ := isNilpotent_lsmul_iff.1 (hM _ (hZ z hz))
    refine isNilpotent_lsmul_iff.2 ⟨e, fun x => ?_⟩
    show f (z ^ e) • x = 0
    rw [map_pow, he]
  let φ : A →ₙₐ[k] B := f
  let lift := inducedLift φ (AddMonoidHom.id M) fun _ _ => rfl
  let s : M →ₗ[B] Induced φ M :=
    { toFun := inducedTmul φ 1
      map_add' := inducedTmul_add_right φ 1
      map_smul' := fun c x => by
        obtain ⟨a, rfl⟩ := hf c
        rw [RingHom.id_apply, smul_inducedTmul, mul_one, show f a = φ a from rfl,
          ← one_mul (φ a), inducedTmul_mul_map]
        show _ = inducedTmul φ 1 (f a • x)
        rw [one_mul]
        rfl }
  exact hasProjectiveDimensionLT_of_retract s lift
    (fun x => (inducedLift_inducedTmul φ (AddMonoidHom.id M) _ 1 x).trans (one_smul B x)) _
    (hasProjectiveDimensionLT_induced φ hsplit M b hA)

/-- A root of a monic polynomial with commuting nilpotent lower coefficients is nilpotent. -/
theorem isNilpotent_of_pow_eq_sum {E : Type*} [Ring E] {x : E} {N : ℕ} {c : Fin N → E}
    (hc : ∀ j, IsNilpotent (c j)) (hcc : ∀ i j, Commute (c i) (c j)) (hcx : ∀ j, Commute (c j) x)
    (hrel : x ^ N = ∑ j, c j * x ^ (j : ℕ)) : IsNilpotent x := by
  refine IsNilpotent.of_pow (m := N) ?_
  rw [hrel]
  exact Commute.isNilpotent_sum
    (fun j _ => Commute.isNilpotent_mul_right ((hcx j).pow_right _) (hc j))
    fun i j _ _ => ((hcc i j).mul_left ((hcx j).symm.pow_left _)).mul_right
      (((hcx i).pow_right _).mul_left (Commute.pow_pow rfl _ _))

/-- Multiplication by a central element. -/
def centralSMul (M : Type w) [AddCommGroup M] [Module A M] (c : A) (hc : ∀ a, Commute c a) :
    M →ₗ[A] M where
  toFun x := c • x
  map_add' := smul_add c
  map_smul' a x := by rw [RingHom.id_apply, smul_smul, (hc a).eq, mul_smul]

/-- Central idempotents that sum to the identity split a bound. -/
theorem hasProjectiveDimensionLT_of_central_idempotents {ι : Type*} (e : ι → A)
    (hc : ∀ j a, Commute (e j) a) (he : ∀ j, e j * e j = e j) {Z : Set A} {b : ℕ}
    (h : ∀ j (N : Type w) [AddCommGroup N] [Module A N] [Module k N] [IsScalarTower k A N]
      [FiniteDimensional k N], (∀ z ∈ Z, IsNilpotent (Algebra.lsmul k k N z)) →
      (∀ x : N, e j • x = x) → HasProjectiveDimensionLT (ModuleCat.of A N) b)
    (s : Finset ι) : ∀ (M : Type w) [AddCommGroup M] [Module A M] [Module k M]
      [IsScalarTower k A M] [FiniteDimensional k M],
      (∀ z ∈ Z, IsNilpotent (Algebra.lsmul k k M z)) → (∀ x : M, (∑ j ∈ s, e j) • x = x) →
      HasProjectiveDimensionLT (ModuleCat.of A M) b := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro M _ _ _ _ _ _ hs
    have : Subsingleton M := subsingleton_of_forall_eq 0 fun x => by
      rw [← hs x, Finset.sum_empty, zero_smul]
    exact hasProjectiveDimensionLT_of_subsingleton M b
  | insert j s hj ih =>
    intro M _ _ _ _ _ hM hs
    let N : Submodule A M := LinearMap.range (centralSMul M (e j) (hc j))
    have : FiniteDimensional k N :=
      inferInstanceAs (FiniteDimensional k (N.restrictScalars k))
    have : FiniteDimensional k (M ⧸ N) :=
      Module.Finite.of_surjective (N.mkQ.restrictScalars k) N.mkQ_surjective
    refine hasProjectiveDimensionLT_of_submodule N b
      (h j N (fun z hz => isNilpotent_lsmul_of_injective N.subtype N.injective_subtype (hM z hz))
        fun x => ?_)
      (ih (M ⧸ N) (fun z hz => isNilpotent_lsmul_of_surjective N.mkQ N.mkQ_surjective (hM z hz))
        fun x => ?_)
    · obtain ⟨y, hy⟩ := x.2
      refine Subtype.ext ?_
      show e j • (x : M) = x
      rw [← hy]
      show e j • e j • y = e j • y
      rw [smul_smul, he]
    · obtain ⟨y, rfl⟩ := N.mkQ_surjective x
      conv_rhs => rw [← hs y, Finset.sum_insert hj, add_smul, map_add]
      rw [← map_smul, show N.mkQ (e j • y) = 0 from
        (Submodule.Quotient.mk_eq_zero N).2 ⟨y, rfl⟩, zero_add]

/-- To bound the projective dimension it is enough to treat the modules killed by given central
elements that act nilpotently. -/
theorem hasProjectiveDimensionLT_of_central_nilpotent {Z C : Set A} {e : A} {b : ℕ}
    (hC : ∀ c ∈ C, ∀ a, Commute c a)
    (hnil : ∀ (N : Type w) [AddCommGroup N] [Module A N] [Module k N] [IsScalarTower k A N]
      [FiniteDimensional k N], (∀ z ∈ Z, IsNilpotent (Algebra.lsmul k k N z)) →
      ∀ c ∈ C, IsNilpotent (Algebra.lsmul k k N c))
    (h : ∀ (N : Type w) [AddCommGroup N] [Module A N] [Module k N] [IsScalarTower k A N]
      [FiniteDimensional k N], (∀ z ∈ Z, IsNilpotent (Algebra.lsmul k k N z)) →
      (∀ x : N, e • x = x) → (∀ c ∈ C, ∀ x : N, c • x = 0) →
      HasProjectiveDimensionLT (ModuleCat.of A N) b) :
    ∀ (r : ℕ) (M : Type w) [AddCommGroup M] [Module A M] [Module k M] [IsScalarTower k A M]
      [FiniteDimensional k M], Module.finrank k M ≤ r →
      (∀ z ∈ Z, IsNilpotent (Algebra.lsmul k k M z)) → (∀ x : M, e • x = x) →
      HasProjectiveDimensionLT (ModuleCat.of A M) b := by
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    intro M _ _ _ _ _ hr hM he
    by_cases hkill : ∀ c ∈ C, ∀ x : M, c • x = 0
    · exact h M hM he hkill
    push Not at hkill
    obtain ⟨c, hc, x₀, hx₀⟩ := hkill
    let f := centralSMul M c (hC c hc)
    let N : Submodule A M := LinearMap.range f
    have : FiniteDimensional k N :=
      inferInstanceAs (FiniteDimensional k (N.restrictScalars k))
    have : FiniteDimensional k (M ⧸ N) :=
      Module.Finite.of_surjective (N.mkQ.restrictScalars k) N.mkQ_surjective
    have hne : N.restrictScalars k ≠ ⊤ := fun htop => by
      obtain ⟨d, hd⟩ := isNilpotent_lsmul_iff.1 (hnil M hM c hc)
      have hsurj : ∀ y : M, ∃ x, c • x = y := fun y => by
        have hy : y ∈ N.restrictScalars k := htop ▸ Submodule.mem_top
        exact hy
      have hpow : ∀ (n : ℕ) (y : M), ∃ x, c ^ n • x = y := fun n => by
        induction n with
        | zero => exact fun y => ⟨y, by rw [pow_zero, one_smul]⟩
        | succ n ihn =>
          intro y
          obtain ⟨x, rfl⟩ := ihn y
          obtain ⟨x', rfl⟩ := hsurj x
          exact ⟨x', by rw [pow_succ, mul_smul]⟩
      obtain ⟨x, hx⟩ := hpow d x₀
      exact hx₀ (by rw [← hx, hd, smul_zero])
    have hpos : 0 < Module.finrank k N :=
      Module.finrank_pos_iff_exists_ne_zero.2
        ⟨⟨c • x₀, x₀, rfl⟩, fun h0 => hx₀ (congrArg Subtype.val h0)⟩
    have hlt : Module.finrank k N < Module.finrank k M := Submodule.finrank_lt hne
    have hadd := (N.restrictScalars k).finrank_quotient_add_finrank
    have hq : Module.finrank k (M ⧸ N) = Module.finrank k (M ⧸ N.restrictScalars k) :=
      (Submodule.Quotient.restrictScalarsEquiv k N).finrank_eq.symm
    refine hasProjectiveDimensionLT_of_submodule N b
      (ih _ (hlt.trans_le hr) N le_rfl
        (fun z hz => isNilpotent_lsmul_of_injective N.subtype N.injective_subtype (hM z hz))
        fun x => Subtype.ext (he x))
      (ih (Module.finrank k (M ⧸ N)) ?_ (M ⧸ N) le_rfl
        (fun z hz => isNilpotent_lsmul_of_surjective N.mkQ N.mkQ_surjective (hM z hz)) fun x => ?_)
    · have hN : Module.finrank k (N.restrictScalars k) = Module.finrank k N := rfl
      omega
    · obtain ⟨y, rfl⟩ := N.mkQ_surjective x
      rw [← map_smul, he]

section corner

variable (φ : A →ₙₐ[k] B) {M' : Type w} [AddCommGroup M'] [Module B M'] [Module k M']
  [IsScalarTower k B M']

variable (M') in
/-- The module induced from the fixed space maps to the module. -/
def cornerLift : Induced φ (restricted φ M') →ₗ[B] M' :=
  inducedLift φ (AddMonoidHom.mk' (fun x : restricted φ M' => (x : M')) fun _ _ => rfl)
    fun _ _ => rfl

/-- The map from the induced module on a class. -/
theorem cornerLift_inducedTmul (y : B) (x : restricted φ M') :
    cornerLift φ M' (inducedTmul φ y x) = y • (x : M') :=
  inducedLift_inducedTmul φ _ _ y x

variable {ι : Type*} [Fintype ι] {u : ι → B}
  (hu : ∀ y, ∃ a : ι → A, y * φ 1 = ∑ j, u j * φ (a j))
include hu

/-- The induced module is generated by the classes at finitely many elements. -/
theorem exists_eq_sum_inducedTmul {N : Type w} [AddCommGroup N] [Module A N]
    (ξ : Induced φ N) : ∃ n : ι → N, ξ = ∑ j, inducedTmul φ (u j) (n j) := by
  induction ξ using induced_induction with
  | zero => exact ⟨0, (Finset.sum_eq_zero fun j _ => Bimodule.balancedTensor.tmul_zero _).symm⟩
  | add ξ ξ' h h' =>
    obtain ⟨⟨n, rfl⟩, ⟨n', rfl⟩⟩ := And.intro h h'
    exact ⟨n + n', by simp only [Pi.add_apply, inducedTmul_add_right, Finset.sum_add_distrib]⟩
  | tmul y n =>
    obtain ⟨a, ha⟩ := hu y
    refine ⟨fun j => a j • n, ?_⟩
    simp only [← inducedTmul_mul_map]
    rw [← inducedTmul_mul_map_one φ y, ha]
    exact map_sum (AddMonoidHom.mk' (fun z => inducedTmul φ z n) fun z z' =>
      inducedTmul_add φ z z' n) _ _

/-- Induction along such a map keeps finite dimension. -/
theorem finiteDimensional_induced (N : Type w) [AddCommGroup N] [Module A N] [Module k N]
    [IsScalarTower k A N] [FiniteDimensional k N] : FiniteDimensional k (Induced φ N) := by
  refine Module.Finite.of_surjective
    ({ toFun := fun n => ∑ j, inducedTmul φ (u j) (n j)
       map_add' := fun n n' => by
        simp only [Pi.add_apply, inducedTmul_add_right, Finset.sum_add_distrib]
       map_smul' := fun r n => by
        simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum,
          algebraMap_smul_inducedTmul] } : (ι → N) →ₗ[k] Induced φ N) fun ξ => ?_
  obtain ⟨n, rfl⟩ := exists_eq_sum_inducedTmul φ hu ξ
  exact ⟨n, rfl⟩

/-- An element that passes the generators and kills the module kills the induced module. -/
theorem smul_induced_eq_zero {w : B} (hw : ∀ j, Commute w (u j)) (ha : ∃ a, w * φ 1 = φ a)
    (h0 : ∀ x : M', w • x = 0) (ξ : Induced φ (restricted φ M')) : w • ξ = 0 := by
  obtain ⟨a, ha⟩ := ha
  obtain ⟨n, rfl⟩ := exists_eq_sum_inducedTmul φ hu ξ
  rw [Finset.smul_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  have h : a • n j = 0 := Subtype.ext <| by
    rw [coe_smul_restricted, ← ha, mul_smul, (n j).2]
    exact h0 _
  rw [smul_inducedTmul, (hw j).eq, ← inducedTmul_mul_map_one φ, mul_assoc, ha,
    inducedTmul_mul_map, h]
  exact Bimodule.balancedTensor.tmul_zero _

/-- If each generator keeps the corner or passes through elements that act by zero, the image of
the unit maps the induced module back to the classes at the unit. -/
theorem map_one_smul_induced
    (hcase : ∀ j, (∃ z, u j * φ 1 = φ z) ∨ ∃ q, (∀ x : M', φ q • x = 0) ∧
      φ 1 * (u j * φ 1) = φ 1 * (u j * φ 1) * φ q)
    (ξ : Induced φ (restricted φ M')) :
    φ 1 • ξ = inducedTmul φ 1 ⟨φ 1 • cornerLift φ M' ξ, map_smul_mem_restricted (φ := φ) 1 _⟩ := by
  let back : Induced φ (restricted φ M') →+ Induced φ (restricted φ M') :=
    AddMonoidHom.mk' (fun ξ => inducedTmul φ 1
      ⟨φ 1 • cornerLift φ M' ξ, map_smul_mem_restricted (φ := φ) 1 _⟩) fun ξ ξ' => by
      rw [← inducedTmul_add_right]
      exact congrArg _ (Subtype.ext (by
        show φ 1 • cornerLift φ M' (ξ + ξ') = _
        rw [map_add, smul_add]
        rfl))
  show φ 1 • ξ = back ξ
  obtain ⟨n, rfl⟩ := exists_eq_sum_inducedTmul φ hu ξ
  rw [Finset.smul_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  show _ = inducedTmul φ 1 _
  rw [smul_inducedTmul, ← inducedTmul_mul_map_one φ (_ * _), mul_assoc]
  rcases hcase j with ⟨z, hz⟩ | ⟨q, hq, hfact⟩
  · rw [hz, ← map_mul, one_mul, ← one_mul (φ z), inducedTmul_mul_map]
    refine congrArg _ (Subtype.ext ?_)
    show φ z • (n j : M') = φ 1 • cornerLift φ M' _
    rw [cornerLift_inducedTmul, ← (n j).2, ← mul_smul (u j), hz, ← mul_smul,
      ← mul_smul, ← map_mul, ← map_mul, one_mul, mul_one]
  · have h : q • n j = 0 := Subtype.ext (hq _)
    rw [hfact, inducedTmul_mul_map, h]
    refine (Bimodule.balancedTensor.tmul_zero _).trans
      ((Bimodule.balancedTensor.tmul_zero _).symm.trans (congrArg _ (Subtype.ext ?_)))
    show (0 : M') = φ 1 • cornerLift φ M' _
    rw [cornerLift_inducedTmul, ← (n j).2, smul_smul, smul_smul, mul_assoc,
      hfact, mul_smul, hq, smul_zero]

/-- An element that passes the generators and is nilpotent on the module is so on the induced
module. -/
theorem isNilpotent_lsmul_induced_of_commute {w : B} (hw : ∀ j, Commute w (u j))
    (ha : ∀ e : ℕ, ∃ a, w ^ e * φ 1 = φ a) (h0 : IsNilpotent (Algebra.lsmul k k M' w)) :
    IsNilpotent (Algebra.lsmul k k (Induced φ (restricted φ M')) w) := by
  obtain ⟨e, he⟩ := isNilpotent_lsmul_iff.1 h0
  exact isNilpotent_lsmul_iff.2
    ⟨e, smul_induced_eq_zero φ hu (fun j => (hw j).pow_left e) (ha e) he⟩

omit hu in
/-- A module is reached from the module induced from its fixed space and modules killed by the
image of the unit. -/
theorem hasProjectiveDimensionLT_of_corner {Z : Set B} {e : B} (hec : ∀ a, Commute e a)
    (hee : e * e = e) {β : ℕ}
    (hI : HasProjectiveDimensionLT (ModuleCat.of B (Induced φ (restricted φ M'))) (β + 1))
    [FiniteDimensional k (Induced φ (restricted φ M'))] [FiniteDimensional k M']
    (hInil : ∀ z ∈ Z, IsNilpotent (Algebra.lsmul k k (Induced φ (restricted φ M')) z))
    (hback : ∀ ξ : Induced φ (restricted φ M'),
      φ 1 • ξ = inducedTmul φ 1 ⟨φ 1 • cornerLift φ M' ξ, map_smul_mem_restricted (φ := φ) 1 _⟩)
    (hβ : ∀ (N : Type w) [AddCommGroup N] [Module B N] [Module k N] [IsScalarTower k B N]
      [FiniteDimensional k N], (∀ z ∈ Z, IsNilpotent (Algebra.lsmul k k N z)) →
      (∀ x : N, e • x = x) → (∀ x : N, φ 1 • x = 0) →
      HasProjectiveDimensionLT (ModuleCat.of B N) β)
    (hM : ∀ z ∈ Z, IsNilpotent (Algebra.lsmul k k M' z)) (heM : ∀ x : M', e • x = x) :
    HasProjectiveDimensionLT (ModuleCat.of B M') (β + 1) := by
  let p := centralSMul (Induced φ (restricted φ M')) e hec
  let N : Submodule B (Induced φ (restricted φ M')) := LinearMap.range p
  have hfix : ∀ x : N, e • x = x := fun x => by
    obtain ⟨y, hy⟩ := x.2
    refine Subtype.ext ?_
    show e • (x : Induced φ (restricted φ M')) = x
    rw [← hy]
    show e • e • y = e • y
    rw [smul_smul, hee]
  have hN : HasProjectiveDimensionLT (ModuleCat.of B N) (β + 1) :=
    hasProjectiveDimensionLT_of_retract N.subtype p.rangeRestrict
      (fun x => Subtype.ext (congrArg Subtype.val (hfix x))) _ hI
  let F := (cornerLift φ M').comp N.subtype
  have : FiniteDimensional k N := inferInstanceAs (FiniteDimensional k (N.restrictScalars k))
  have : FiniteDimensional k (LinearMap.ker F) :=
    inferInstanceAs (FiniteDimensional k ((LinearMap.ker F).restrictScalars k))
  have : FiniteDimensional k (M' ⧸ LinearMap.range F) := Module.Finite.of_surjective
    ((LinearMap.range F).mkQ.restrictScalars k) (LinearMap.range F).mkQ_surjective
  let incl : LinearMap.ker F →ₗ[B] Induced φ (restricted φ M') :=
    N.subtype.comp (LinearMap.ker F).subtype
  have hincl : Function.Injective incl :=
    N.injective_subtype.comp (LinearMap.ker F).injective_subtype
  have hker : HasProjectiveDimensionLT (ModuleCat.of B (LinearMap.ker F)) β := by
    refine hβ (LinearMap.ker F)
      (fun z hz => isNilpotent_lsmul_of_injective (N := LinearMap.ker F) incl hincl (hInil z hz))
      (fun x => Subtype.ext (hfix x.1)) fun x => Subtype.ext (Subtype.ext ?_)
    show φ 1 • ((x.1 : N) : Induced φ (restricted φ M')) = 0
    rw [hback]
    refine (congrArg _ (Subtype.ext ?_)).trans (Bimodule.balancedTensor.tmul_zero _)
    show φ 1 • cornerLift φ M' _ = 0
    rw [show cornerLift φ M' ((x.1 : N) : Induced φ (restricted φ M')) = 0 from x.2, smul_zero]
  have hcoker : HasProjectiveDimensionLT (ModuleCat.of B (M' ⧸ LinearMap.range F)) β := by
    refine hβ _ (fun z hz => isNilpotent_lsmul_of_surjective _
      (LinearMap.range F).mkQ_surjective (hM z hz)) (fun x => ?_) fun x => ?_
    · obtain ⟨y, rfl⟩ := (LinearMap.range F).mkQ_surjective x
      rw [← map_smul, heM]
    · obtain ⟨y, rfl⟩ := (LinearMap.range F).mkQ_surjective x
      rw [← map_smul]
      refine (Submodule.Quotient.mk_eq_zero _).2
        ⟨p.rangeRestrict (inducedTmul φ 1 ⟨φ 1 • y, map_smul_mem_restricted (φ := φ) 1 y⟩), ?_⟩
      show cornerLift φ M' (e • inducedTmul φ 1 _) = _
      rw [map_smul, cornerLift_inducedTmul, one_smul, heM]
  refine hasProjectiveDimensionLT_of_submodule (LinearMap.range F) (β + 1) ?_
    (hasProjectiveDimensionLT_of_ge _ β (β + 1) (Nat.le_succ β))
  refine hasProjectiveDimensionLT_of_surjective F.rangeRestrict F.surjective_rangeRestrict β ?_ hN
  rw [LinearMap.ker_rangeRestrict]
  exact hker

end corner

end FloerLinks.Webster.QuiverHecke

end
